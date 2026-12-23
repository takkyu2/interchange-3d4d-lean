#!/usr/bin/env python3
"""Independent exact finite-circuit checks using integer arithmetic and exact rationals."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import prod

S = range(6)
G = range(3)
layouts = ((0, 2, 4), (0, 1, 2))
T = (0, 2)
rates = ((1, 3), (2, 5), (3, 4))
D = prod(d for _, d in rates)
cases = Counter()


def check(condition):
    if not condition:
        raise ArithmeticError("finite identity failed")


def weights(params):
    for bits in product((0, 1), repeat=len(params)):
        yield bits, prod(a if b else d-a for b, (a, d) in zip(bits, params))


def subsets(items):
    for bits in product((0, 1), repeat=len(items)):
        yield tuple(x for x, b in zip(items, bits) if b)


def next_pin(pi, pins, x):
    """A *positive* number of steps. Also return visits to the input gates."""
    gates = []
    y = x
    for _ in pi:
        gates.append(y // 2)
        y = pi[y]
        if y in pins:
            return y, gates
        if y == x:
            break
    check(y == x)
    return None, gates


def det(a):
    if not a:
        return 1
    return sum((-1)**j * x * det([r[:j] + r[j+1:] for r in a[1:]])
               for j, x in enumerate(a[0]))


def expected_entrances(base, dead, states, P):
    """Verify the conditioned equation and the determinant formula independently."""
    live = [i for i in S if i not in dead]
    inner = [i for i in live if i not in P]
    mass = sum(w for _, w, _, _ in states)
    forced = D
    k = [[0] * len(S) for _ in S]  # D times row transition probabilities
    for g, (a, d) in enumerate(rates):
        x, y = 2*g, 2*g+1
        if x in dead and y in dead:
            cases["dead gates"] += 1
            continue
        if x in dead or y in dead:
            bit, = {bits[g] for bits, _, _, _ in states}
            forced = forced // d * (a if bit else d-a)
            a = d * bit
            cases["forced gates"] += 1
        else:
            switched = sum(w for bits, w, _, _ in states if bits[g])
            cases["live gates with changed conditional bias"] += int(switched*d != a*mass)
        for i in (x, y):
            k[i][base[i]] = (d-a)*D//d
            k[i][base[i ^ 1]] = a*D//d
    check(all(sum(k[i][j] for j in live) == D for i in live))
    # A = D(I - K_QQ) in row convention. Its determinant also gives
    # the cost of having no *additional* internal cycles.
    matrix = [[D*(i == j) - k[i][j] for j in inner] for i in inner]
    delta = det(matrix)
    check(delta * forced == mass * D**len(inner))
    cases["conditioning masses"] += 1
    for b in P:
        h = [sum(w for _, w, _, end in states if end[i] == b) for i in S]
        arriving = [mass * (i == b) if i in P else h[i] for i in S]
        for i in live:
            check(h[i]*D == sum(k[i][j]*arriving[j] for j in live))
            cases["one-point equations"] += 1
        # Eliminate Q by Cramer's rule and compare all P x P entries.
        nums = [det([r[:j] + [k[i][b]] + r[j+1:] for r, i in zip(matrix, inner)])
                for j in range(len(inner))]
        for i in P:
            rhs = k[i][b]*delta + sum(k[i][j]*z for j, z in zip(inner, nums))
            check(h[i] * D * delta == mass * rhs)
            cases["Schur complement entries"] += 1


def product_bounds(states, P):
    colorings = [dict(zip(P, bits)) for bits in product((0, 1), repeat=3)]
    colorings.append(dict(zip(P, (5, 1, 3))))
    for a in subsets(P):
        if not a:
            continue
        for f in colorings:
            joint = sum(w * prod(f[end[x]] for x in a) for _, w, _, end in states)
            marg = [sum(w * f[end[x]] for _, w, _, end in states) for x in a]
            check(joint * D**(len(a)-1) <= prod(marg))
            check(prod(marg)*len(a)**len(a) <= sum(marg)**len(a))
            cases["common product bounds"] += 1


pin_rates = ((1, 5), (2, 3), (1, 4), (1, 2), (3, 7), (4, 5))
Q = prod(d for _, d in pin_rates)
marks = [(frozenset(i for i in S if bits[i]), w) for bits, w in weights(pin_rates)]


def random_pins(states, fixed):
    missed = 0
    strict = [0, 0]
    loose = 0
    for r, prob in marks:
        pins = r | fixed
        cut = pins.union(T)
        for _, w, pi, _ in states:
            end = [next_pin(pi, cut, x)[0] for x in T]
            hit = [y in T and y not in r for y in end]
            avoid = all(next_pin(pi, pins, x)[0] is None for x in T)
            check(avoid == all(hit))
            missed += prob*w*avoid
            for j in range(2):
                strict[j] += prob*w*hit[j]
            loose += prob*w*sum(y in T for y in end)
            cases["random pin configurations"] += 1
    check(missed * (D*Q) <= prod(strict))
    check(4 * prod(strict) <= loose**2)
    cases["averaged pin inequalities"] += 1


def wiring(base, P):
    records = []
    groups = defaultdict(list)
    for bits, w in weights(rates):
        pi = tuple(base[i ^ bits[i//2]] for i in S)
        paths = [next_pin(pi, P, i) for i in S]
        end = [e for e, _ in paths]
        check(sorted(end[i] for i in P) == list(P))
        dead = frozenset(i for i in S if end[i] is None)
        record = bits, w, pi, end
        groups[dead].append(record)
        records.append(record)
        cases["states with internal cycles"] += bool(dead)
        cases["states revisiting a switch from a pin"] += any(
            len(paths[i][1]) > len(set(paths[i][1])) for i in P)
        cases["states"] += 1
    check(sum(w for _, w, _, _ in records) == D)
    for dead, states in groups.items():
        expected_entrances(base, dead, states, P)
    product_bounds(records, P)
    if P == layouts[0]:  # random_pins replaces all the cuts, so one pass suffices
        for e in (frozenset(), frozenset([4])):
            random_pins(records, e)
    cases["wiring and pin layout pairs"] += 1


def controls():
    # A deterministic 3-cycle, two test sites and one fair extra pin.
    conditional = []
    for pins in ((0, 1), (0, 1, 2)):
        n = sum(next_pin((1, 2, 0), pins, x)[0] in (0, 1) for x in (0, 1))
        conditional.append(Fraction(n, 2))
    left, right = sum(r*r for r in conditional)/2, (sum(conditional)/2)**2
    check(left > right)
    print(f"Jensen control (0 1 2): E[r^2] = {left} > E[r]^2 = {right}")
    # Giving each input its own target violates the common-set conclusion.
    fixed_points = [sum(pi[i] == i for i in range(2)) for pi in permutations(range(2))]
    joint = Fraction(fixed_points.count(2), 2)
    separate = Fraction(sum(fixed_points), 4)**2
    check(joint > separate)
    print(f"Different targets: both fixed with probability {joint} > product {separate}")
    # If the same fair swap is iterated, a two-point orbit always returns
    # by the second step. Redrawing for the second step changes this event.
    def long(g, h):
        return int(g != 0 and (g ^ h) != 0)
    same = Fraction(sum(long(g, g) for g in range(2)), 2)
    fresh = Fraction(sum(long(g, h) for g, h in product(range(2), repeat=2)), 4)
    check(same == 0 and fresh == Fraction(1, 4))
    print(f"Two-point control: P(no return by step 2), fixed = {same}, redrawn = {fresh}")


if __name__ == "__main__":
    for perm in permutations(S):
        for layout in layouts:
            wiring(perm, layout)
        cases["wirings"] += 1
    check(cases["states"] == 720*8*2 and all(cases.values()))
    for label, count in sorted(cases.items()):
        print(f"{label}: {count}")
    controls()
    print("All finite checks passed.")

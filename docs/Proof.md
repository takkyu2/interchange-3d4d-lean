# Proof Guide: Infinite and Macroscopic Cycles in Random Interchange in Dimensions Three and Four

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Verification](Verification.md)

This guide presents the complete mathematical proof formalized in Lean 4 and
maps every stage of the argument to the eighty-seven implementation modules
under `Toth34/` and the top-level entry point [`Solution.lean`](../Solution.lean).
We follow the notation of the [overview](../README.md): on the integer lattice
$\mathbb Z^d$ ($d \in \lbrace 3, 4 \rbrace$) and on periodic tori $(\mathbb Z / N\mathbb Z)^d$
with $N = L + 3 \ge 3$ and volume $V = N^d$, every undirected nearest-neighbor
bond carries an independent rate-one Poisson clock, the process starts at the
identity permutation, every cycle has weight one, and the random permutation
$\pi_s$ frozen at a fixed real time $s > 0$ is iterated without resampling the
clocks. No external theorem, numerical simulation, or heuristic extrapolation is
assumed; every estimate is proved from first principles over Mathlib.

## Module architecture

All eighty-seven modules under `Toth34/` are reachable from
[`Solution.lean`](../Solution.lean), and no proof module imports
[`Challenge.lean`](../Challenge.lean). In dependency order, the development
splits into seven layers:

| Mathematical stage | Lean modules |
| --- | --- |
| Model, clock laws, torus geometry, stabilization, and infinite-volume bridge | `Cycles`, `Model`, `Labels`, `Ranks`, `ClockFactors`, `PeriodLaw`, `PeriodWords`, `Torus`, `Locality`, `Measurability`, `Stabilization`, `Limits`, `LocalAction`, `Bridge`, `Fractions` |
| Finite product laws, directed circuits, and unweighted simultaneous pin bounds | `ReaderLaw`, `Products`, `ExpBase`, `StepPrice`, `ReadProduct`, `Routes`, `Travel`, `Scheme`, `Tracks`, `PinTest`, `Ports`, `RandomTest`, `Circuit`, `Schedule`, `CycleWord` |
| Pin induction, thinning, real-parameter continuation, and first-moment recovery | `Marks`, `Frame`, `AddPins`, `Thin`, `Moment`, `Continuity`, `Mass` |
| Conditioned one-point harmonic equation, interpolation, and two-end dissipation | `Observe`, `Flip`, `Output`, `Gate`, `Mix`, `Graph`, `Heat`, `Dirichlet`, `PeriodEnergy`, `Interpolate`, `Growth`, `LocalBound`, `Oscillation`, `Source`, `Signal`, `Increment`, `ExtraPin`, `Experiment`, `AvgCharge`, `Score`, `Windows` |
| Sparse obstacles, multiscale cube averaging, and torus spatial estimates | `Covering`, `Cube`, `Rect`, `Chart`, `Witness`, `SparseTree`, `Risk`, `Charge`, `Shell`, `Shift`, `Averaging`, `LevelsGrid`, `Anchor`, `SumOsc`, `MarkCount`, `Scatter`, `Volume`, `Fitting` |
| Global parameter profile and continuous-time Bernoulli mesh limit | `Powers`, `Network`, `ClockTimes`, `EqualBins`, `PoissonVoid`, `PoissonInputs`, `ClockMesh`, `MeshOrder`, `Physical`, `MeshTime` |
| Final assembly of the unconditional theorems | `Conclusion`, `Solution` |

## 1. Continuous-time Poisson clocks, torus geometry, and local stabilization

To construct the infinite-volume permutation $\pi_s$ on $\mathbb Z^d$ and couple
it simultaneously with every periodic torus $(\mathbb Z / N\mathbb Z)^d$
($N = L + 3$), [`Toth34/Model.lean`](../Toth34/Model.lean) partitions $[0, s]$
into $b = \lceil 16s \rceil + 1$ equal layers of length $\tau = s / b$. Each
undirected nearest-neighbor bond is uniquely represented by its base site
$x \in \mathbb Z^d$ and a positive coordinate direction $i \in \mathrm{Fin}(d)$.
Independently across all bonds and layers, each bond receives a Poisson ring
count of mean $\tau$ together with an independent sequence of uniform relative
times on $[0, 1]$ (with only the entries indexed below the ring count used).

### Period-level Poisson law and word probabilities

By Fubini exchange of the product measure over edges and layers,
[`Period.all_counts`](../Toth34/PeriodLaw.lean#L75) proves that the total ring
counts over all $b$ layers form an independent product of Poisson variables of
mean $s$ across all bonds. Sorting rings within each layer (breaking null-set
ties lexicographically) and applying binomial convolution across layers in
[`Period.full_law`](../Toth34/PeriodWords.lean#L133) yields, for every finite
edge set $F$ and every ordered edge word $w \in F^{\ast}$,

```math
\Pr(\text{chronological edge word on } F \text{ equals } w) = e^{-\lvert F \rvert s}\frac{s^{\lvert w \rvert}}{\lvert w \rvert!}.
```

### Simple torus geometry and translation invariance

On the centered box `sites d L` of side length $N = L + 3 \ge 3$,
[`Torus.simple`](../Toth34/Torus.lean#L119) verifies that every adjacent
unordered pair (including boundary wraparound) corresponds to a unique bond in
`bonds d L`, with $\lvert V \rvert = N^d$ vertices and $d N^d$ undirected bonds
([`Torus.sizes`](../Toth34/Torus.lean#L28)). Applying the realized torus swaps
in chronological order defines a bijection `box s L ω` fixing all sites outside
`sites d L` ([`Torus.permutation`](../Toth34/Torus.lean#L147)), and cyclic
coordinate translations conjugate the permutation while preserving the ordered
word law, so every torus vertex has the same return-time tail as the origin
([`Torus.vertex_tail`](../Toth34/Torus.lean#L315)).

### Finite closed sets and infinite-volume stabilization

In a single layer, a bond rings with probability $1 - e^{-\tau} \le 1/16$. For
$d \le 4$, at most $2d \le 8$ bonds meet any site, so the number of candidate
$n$-step nearest-neighbor escape supports from $x$ is at most $8^n$, and
[`trap_tail`](../Toth34/Locality.lean#L155) bounds the failure probability of
finding a finite closed set around $x$ within radius $n$ by $2^{-n}$. Taking a
countable intersection over all sites and layers gives a full-measure event on
which every layer admits a finite `ClosedLayer` around every site, whose local
chronological product `localRun` agrees with all sufficiently large tori.
Because each closed set is finite and mapped into itself injectively, every
layer limit is bijective ([`Regular.limit`](../Toth34/Stabilization.lean#L146)),
and composing the $b$ layers establishes coordinatewise measurability,
almost-sure bijectivity, eventual agreement of every fixed finite iterate
$(x, n)$, and pathwise chronological local action
([`construction`](../Toth34/Stabilization.lean#L208),
[`lattice_action`](../Toth34/LocalAction.lean#L13)).

## 2. Cycle-fraction normalization and finite-to-infinite transfer

For any finite window $V$ and map $\pi : X \to X$, define
`orbitIn V π x` to be the set of vertices in $V$ reached from $x$ under
nonnegative iterates of $\pi$, and set

```math
\mathrm{pairMass}(V, \pi) = \frac{1}{\lvert V \rvert^2}\sum_{x \in V} \lvert \mathrm{orbitIn}(V, \pi, x) \rvert.
```

When $\pi$ is injective and preserves $V$, the fibers of $x \mapsto \mathrm{orbitIn}(V, \pi, x)$
are precisely the distinct cycles of $\pi$ in $V$, so a cycle of length $j$
contributes $j^2$ to the numerator. Integrating over the clock law in
[`cycle_fraction`](../Toth34/Fractions.lean#L55) gives

```math
\mathrm{pairProb}(d, s, L) = \mathbb{E}_{N,s}\left[\sum_C \left(\frac{\lvert C \rvert}{N^d}\right)^2\right],
```

where each distinct cycle $C$ (including fixed points) is counted once. (The
independent consumer check [`independent_sites`](../scripts/Projection.lean#L83)
also confirms directly that `pairMass V π` equals the probability under the
product of two uniform distributions on $V$ that two sites lie in the same
orbit.)

If a vertex $x$ returns within $a$ positive steps, its orbit has cardinality at
most $a$; otherwise its orbit has cardinality at most $\lvert V \rvert$. Summing over
$x \in V$ proves the deterministic inequality [`pairMass_le_tail`](../Toth34/Cycles.lean#L44).
Integrating over the clock law and invoking translation invariance
([`Torus.mass_expectation`](../Toth34/Torus.lean#L340)) gives, for every
$a, L \in \mathbb N$,

```math
\mathrm{pairProb}(d, s, L) \le \frac{a}{N^d} + \mathrm{torusTail}(d, s, a, L).
```

Holding $a$ fixed and letting $L \to \infty$ sends $a / N^d \to 0$ (for $d \ge 1$)
and $\mathrm{torusTail}(d, s, a, L) \to \mathrm{latticeTail}(d, s, a)$
([`volume_limit`](../Toth34/Limits.lean#L36)). Letting $a \to \infty$ then sends
$\mathrm{latticeTail}(d, s, a) \to \theta(d, s)$ by monotone intersection
([`cutoff_limit`](../Toth34/Limits.lean#L55)), proving

```math
\liminf_{L \to \infty} \mathrm{pairProb}(d, s, L) \le \theta(d, s)
```

in [`bridge`](../Toth34/Bridge.lean#L63). Consequently, any strictly positive
asymptotic lower bound on `pairProb d s L` simultaneously proves both
conclusions of `Existence d` ([`existence_of_uniform_pair_bound`](../Toth34/Bridge.lean#L75)).

## 3. Discrete-time circuits and unweighted simultaneous pin bounds

To prove a volume-independent lower bound on `pairProb d s L`, we first work on
a finite discrete-time space-time circuit approximating the period $[0, s]$.
Dividing the period into $J$ complete sweeps over all $M = d V$ torus bonds in a
fixed order, each gate swaps independently with probability $\lambda = 1 - e^{-s/J}$.
The space-time wires are indexed by pairs `(phase, site)` immediately before
each gate; cycling from the final phase back to phase zero turns one spatial
period into a single return to phase zero ([`Toth34/Circuit.lean`](../Toth34/Circuit.lean),
[`Toth34/CycleWord.lean`](../Toth34/CycleWord.lean)). Crucially, revisiting a
gate on a subsequent period always reads the same realized switch value.

Given a set of space-time pins $P$, let $B_P$ denote the union of all cycles in
the circuit that never visit $P$. Because $B_P$ is invariant under the circuit
permutation, every phase slice $B_{P, i}$ has the same cardinality; set
$z_P = \lvert B_{P, 0} \rvert / V$. For a real mean pin count $\nu \in [0, V]$, let
$\mathcal R_\nu$ be the independent Bernoulli field placing a pin at each
phase-zero vertex with probability $\nu / V$, without reweighting the clock
law. Define

```math
q(\nu) = \Pr(z_{\mathcal{R}_\nu} > \delta), \qquad G(P) = \{z_P \le \delta\}.
```

For any deterministic pin set $E$, independent Bernoulli pin field $R$, and
nonempty test set $T$ contained in a single phase slice, we bound the
probability that every point of $T$ belongs to $B_{E \cup R}$ in terms of the
averaged one-point return probability to $T$:

### Product-measure adaptive exposure without loop weights

Consider a general finite directed wiring with independent two-port switches and
a pin set $P$ containing $T$. For each $x \in P$, follow the permutation for at
least one step until the first return $\sigma(x) \in P$ (or `none` if $x$ lies
on an unpinned cycle). Given a common strictly positive payoff $b > 0$ on exits,
set $X_i = b(\sigma(i))$ and $W = \prod_{i \in T} X_i$ (extending to nonnegative
payoffs $b \ge 0$ by replacing $b$ with $b + \eta$ and letting
$\eta \downarrow 0$ in `Wiring.common_product`). If two paths from $T$ traverse
the two inputs of the same switch, flipping that switch leaves the set of exits
reached by $T$ invariant and preserves $W$ even if internal cycles are created
([`Toth34/Tracks.lean`](../Toth34/Tracks.lean)). Processing the readers
$i \in T$ sequentially and writing $F_i(A) = \mathbb E[X_i \mid A]$ for the
conditional expectation given the switches recorded in $A$, multiplying a
martingale-like density $H$ by the conditional likelihood ratio
$D = F_i(A') / F_i(A)$ only when a switch is read for the very first time
globally keeps $\mathbb E[H] = \prod_{i \in T} \mathbb E[X_i]$ constant, while
on the event $\mathrm{skip}$ that the switch was already seen by an earlier
reader (so the update is skipped) the invariance of $W$ gives
$\mathbb E[\mathbf 1_{\mathrm{skip}} W \log D] \le \mathbb E[\mathbf 1_{\mathrm{skip}} W (D - 1)] = 0$
([`Toth34/ExpBase.lean`](../Toth34/ExpBase.lean),
[`Toth34/StepPrice.lean`](../Toth34/StepPrice.lean),
[`Toth34/ReadProduct.lean`](../Toth34/ReadProduct.lean)). Summing and using
$W \log(H / W) \le H - W$ gives $\mathbb E[W] \le \prod_{i \in T} \mathbb E[X_i]$,
and AM–GM yields [`Wiring.power_test`](../Toth34/PinTest.lean#L107) without
dividing by zero-probability histories.

### Coupling random pins as switches

Rather than conditioning on $R$ before taking the $\lvert T \rvert$-th power
(which fails in general by Jensen's inequality),
[`Toth34/Ports.lean`](../Toth34/Ports.lean) attaches an external port and a
two-way switch before every wire. A random pin at wire $x$ corresponds to
switching $x$ onto its external port. Applying `Wiring.power_test` to the joint
product law of clocks and port switches gives
[`Wiring.random_power`](../Toth34/RandomTest.lean#L70):

```math
\Pr(T \subseteq B_{E \cup R}) \le \left(\frac{1}{\lvert T \rvert} \sum_{x \in T} \Pr\bigl(\sigma_{E \cup T \cup R}(x) \in T\bigr)\right)^{\lvert T \rvert},
```

where the expectation inside the power already averages over both the clocks and
the random pins $R$.

## 4. Finite induction, thinning, real-parameter continuation, and pair-mass recovery

Fix bootstrap levels $0 < \delta \le p < 1$ with $4096 \delta \le p$ and an
integer $m_{\star} \ge 1$ satisfying $2 \cdot 2^{-m_{\star}} < \delta / 8$, and set
$N_0 = 1024 m_{\star} / \delta$ ([`Toth34/Frame.lean`](../Toth34/Frame.lean)). The
abstract one-point input `Deck.OnePoint` asks for the following implication:
for any $\rho \in [\delta, p]$, sparse test set $T$ of size $m \ge 1$ at some
phase, deterministic pins $E$, and auxiliary independent failure-pin field $F$
of mean $K = 1024 m / \rho$ at the test phase (coupled into the total pin set
$P = E \cup T \cup R$ with $R$ containing $F$), if $\Pr(G(P)^c) \le \delta / 8$
and every deterministic addition $U$ and sparse set $A$ at any phase satisfies

```math
\Pr\bigl(G(P \cup U),\ A \subseteq B_{P \cup U}\bigr) \le p^{\lvert A \rvert}, \tag{I}
```

then the averaged one-point return probability satisfies $r \le \rho / 2$.

Given `Deck.OnePoint`, four elementary steps close the finite-volume lower bound.

### Pin addition by finite induction

Fix $\nu \in [0, V]$ with $q(\nu) \le \delta / 8$. Inducting on the number of
unpinned space-time wires proves that for every deterministic pin set $E$ and
sparse test set $T$,

```math
\Pr\bigl(G(E \cup \mathcal{R}_\nu),\ T \subseteq B_{E \cup \mathcal{R}_\nu}\bigr) \le p^{\lvert T \rvert}. \tag{II}
```

When $T$ is nonempty and not contained in $E$, introducing an independent
failure field $F$ of mean $K = 1024 \lvert T \rvert / p$ enlarges the pin set so
that the inductive hypothesis verifies (I) for every deterministic extra pin $U$
and yields $r \le p / 2$. On the event $G(E \cup \mathcal R_\nu)$, the missed
phase slice has size $j \le \delta V$, so $F$ avoids it with conditional
probability $(1 - K / V)^j \ge e^{-2 K \delta} \ge 2^{-\lvert T \rvert}$
(whenever $2 K \le V$). Combining this cost with `random_power` yields
$(p / 2)^{\lvert T \rvert} / 2^{-\lvert T \rvert} = p^{\lvert T \rvert}$
([`AddPins.bootstrap`](../Toth34/AddPins.lean#L135)).

### Pin thinning

For $N_0 \le \nu \le V$ with $2 N_0 \le V$, decompose $\mathcal R_\nu$ as the
independent union of a Bernoulli field of intensity $(\nu - N_0) / (V - N_0)$
and a failure field $F$ of intensity $N_0 / V$. Applying `Deck.OnePoint` at
$\rho = \delta$ and $m = m_{\star}$ with (II) supplying (I), while keeping all
of $\mathcal R_\nu$ in the simultaneous test, bounds
$\Pr(T \subseteq B_{\mathcal R_\nu}) \le (\delta / 2)^{m_{\star}}$ for every
sparse phase-zero test $T$ of size $m_{\star}$
([`Thin.small_misses`](../Toth34/Thin.lean#L43)).

### Uniform sampling and real-parameter continuation

Sampling $m_{\star}$ vertices uniformly with replacement at phase zero, the
probability of collision or sparsity failure is at most $\delta^{m_{\star}} / 2$
for all sufficiently large torus side lengths $N$. On
$\lbrace z_{\mathcal R_\nu} > \delta \rbrace$, all $m_{\star}$ samples therefore
land in $B_{\mathcal R_\nu, 0}$ and form a sparse set with conditional
probability at least $\delta^{m_{\star}} / 2$, forcing

```math
q(\nu) \le 2 \cdot 2^{-m_{\star}} < \frac{\delta}{8}.
```

Since $q(\nu)$ is a finite polynomial (hence continuous) in the real mean pin
count $\nu \in [N_0, V]$ and satisfies $q(V) = 0$, the intermediate value
theorem rules out $q(N_0) \ge \delta / 8$
([`Continuity.continuation`](../Toth34/Continuity.lean#L75)).

### First-moment recovery of pair mass

Because $0 \le z \le 1$,
$\mathbb E[z_{\mathcal R_{N_0}}] \le \delta + q(N_0) \le 1/2$. For a fixed
clock realization, a cycle of length $j$ hits $\mathcal R_{N_0}$ with
probability at most $N_0 j / V$ by a union bound, so averaging over a uniform
starting vertex yields

```math
\frac{1}{2} \le 1 - \mathbb{E}[z_{\mathcal{R}_{N_0}}] \le N_0 \mathbb{E}\left[\sum_C \left(\frac{\lvert C \rvert}{V}\right)^2\right]
```

([`Mass.pair_bound`](../Toth34/Mass.lean#L96)).

## 5. Conditioned one-point equation, signed interpolation, and two-end dissipation

To discharge `Deck.OnePoint`, fix the pin set $P$ and expose only the union
$O = B_P$ of unpinned space-time cycles. Let $f$ denote the conditional
probability of reaching $T$ on arrival at a wire, and let $v$ denote the
conditional probability of reaching $T$ after taking at least one step.

### Exact local harmonic equation

Although conditioning on $O$ can alter the bias of a gate whose two inputs both
lie outside $O$, for any realized configuration $\omega$ with $B_{\pi_\omega, P} = O$,
if the two outputs of that gate have distinct arrival payoffs then neither path
to $P$ can return to the gate's inputs; hence flipping the gate leaves both
$\mathbf 1_{\lbrace B_{\pi, P} = O \rbrace}$ and the difference of arrival payoffs at its
two fixed outputs unchanged ([`Flip.gap_eq`](../Toth34/Gate.lean#L42)). Averaging
over the gate in the underlying product measure yields an exact one-point
harmonic equation ([`Switch.harmonic`](../Toth34/Gate.lean#L99)): at a gate with
both inputs free, the effective operator averages the identity and the swap with
weights $1 - \lambda$ and $\lambda$; at a gate with one input in $O$, the free
input follows the realized forced bijection; at a gate with both inputs in $O$,
both exit probabilities vanish (so the choice of bijection is immaterial). (An
independent check in [`scripts/Schur.lean`](../scripts/Schur.lean#L204) also
verifies the equivalent matrix Schur-complement and Cramer's-rule identity on
arbitrary finite circuits, and
[`scripts/check_examples.py`](../scripts/check_examples.py) checks all 11,520
states across all 720 output permutations of three binary switches on six wires
with two pin layouts and fixed rational biases in exact arithmetic.)

### Two-end energy identity

Let $C_+$ and $C_-$ denote the propagations over the first $n$ complete sweeps
and the reversed last $n$ complete sweeps of one period, where $2n \le J$ and
$u \le n \lambda \le 2u$. Because every single-gate operator is self-adjoint and
doubly stochastic (so every phase list $l$ satisfies
$\mathcal H_l^* = \mathcal H_{l^{\mathrm{rev}}}$ and does not increase the
$\ell^2$ norm), [`Circuit.both_ends`](../Toth34/PeriodEnergy.lean#L73) proves

```math
\sum_{x \in T} v(x) + \lVert f \rVert_2^2 - m \le \langle f, v \rangle \le \frac{1}{2}\bigl(\lVert C_+ f \rVert_2^2 + \lVert C_- f \rVert_2^2\bigr).
```

Retaining $\lVert f \rVert_2^2 - m$ is essential to cancel the initial norm in the
interpolation below.

### Signed zero-sum interpolation and sweep dissipation

On the good event where $k = \lvert F \rvert \ge K / 2$, $F \cap T = \varnothing$,
and $F$ is wide (`Spatial.failureOK`), set $b = m / k \le 1$ and
$S = \mathbf 1_T - b \mathbf 1_F$. Along either end's $j$-sweep propagation
$C_j$, define

```math
W_j = C_j\bigl(f + (j/n - 1) S\bigr), \qquad W_j' = W_j + \frac{1}{n} C_j S.
```

Then $\lVert W_0 \rVert_2^2 = \lVert f \rVert_2^2 - m + m^2 / k \le \lVert f \rVert_2^2 - m + 2 m^2 / K$,
$W_n = C_\pm f$, and

```math
\lVert W_j' \rVert_2^2 - \lVert W_j \rVert_2^2 \le \frac{2}{n}\langle C_j S, W_j' \rangle
```

([`Toth34/Interpolate.lean`](../Toth34/Interpolate.lean)). Because
$\sum_x S(x) = 0$, we may subtract any spatial constant $z \in [0, 1]$ from
$W_j'$ inside the inner product ([`Toth34/Source.lean`](../Toth34/Source.lean),
[`Toth34/Signal.lean`](../Toth34/Signal.lean)). Under $\lambda \le 1 / 128$ and
$M \lambda \le 1$, during a sweep in which no realized swap fires, the obstacle
slice of $O$ is stationary and the $\ell^2$ dissipation of the sweep is at least
$\lambda D(W_j') / (2 + 8 M \lambda) \ge \lambda D(W_j') / 10$, where $D$ is the
Dirichlet energy over edges with both endpoints free
([`Toth34/Heat.lean`](../Toth34/Heat.lean),
[`Toth34/Dirichlet.lean`](../Toth34/Dirichlet.lean)). Sweeps with at least one
realized swap occur with unconditional probability at most $M \lambda$ and are
bounded crudely by $2m / n$ ([`Toth34/Increment.lean`](../Toth34/Increment.lean)).
A dominating positive kernel bounds the expected mass escaping beyond radius
$R \ge 512 u$ by $1 / u$ ([`Toth34/Growth.lean`](../Toth34/Growth.lean),
[`Toth34/LocalBound.lean`](../Toth34/LocalBound.lean)). Combining the spatial
constant $\beta$ and bad-center probability $\varepsilon$ from Section 6 via
$2a \le u a^2 / (20 \beta) + 20 \beta / u$ absorbs both test and failure energy
terms into the sweep dissipation without assuming that $C_j f$ vanishes on $F$
at intermediate times, yielding

```math
r \le \frac{2m}{K} + \frac{40\beta}{u} + 6\left(\varepsilon + \frac{1}{u}\right) + 2 M \lambda + \frac{\delta}{8} + \frac{4}{K} + \frac{\delta}{16} \le \frac{\rho}{2}
```

in [`Pace.onePoint`](../Toth34/Windows.lean#L115) and [`Pace.pair`](../Toth34/Windows.lean#L121).

## 6. Volume-independent multiscale spatial averaging in dimensions three and four

Fix a large integer scale ratio $B \ge \max(100000, 81^4 \cdot 320^2, 8^{111})$,
and for any integer side length $N \ge 1000$ set
$H = \lfloor \log_B \lfloor N / 1000 \rfloor \rfloor$, so that
$1000 B^H \le N < 1000 B^{H+1}$ without restricting $N$ to powers of $B$
([`Toth34/Covering.lean`](../Toth34/Covering.lean),
[`Toth34/Chart.lean`](../Toth34/Chart.lean)). Take localization radius $R = B^n$
(with $n \in \mathbb N$ chosen in Section 7). A set is *sparse* if every
periodic $\ell^\infty$-ball of radius $B^j$ contains at most $6 \cdot 2^j$
points, and *wide* if it contains at most $6 \cdot 8^j$ points.

* **Bad-block trees and rare irregular centers.** At level $0$, a block is bad
  if its ball of radius $16$ contains at least $6$ obstacles from $O$; at higher
  levels, a block is bad if it contains two sufficiently separated bad child
  blocks ([`Toth34/Witness.lean`](../Toth34/Witness.lean)). Extracting leaves
  from any witness tree of depth $j$ produces $6 \cdot 2^j$ obstacles forming a
  sparse set ([`Toth34/SparseTree.lean`](../Toth34/SparseTree.lean)). Summing
  the joint hypothesis (I) over all candidate trees and windows around a fixed
  center $x$ (using no conditional independence of obstacles) proves in
  [`Chart.rare`](../Toth34/Risk.lean#L93) that the probability that $x$ is
  irregular on the good event $G$ is at most $C(B) R^4 p^6$.
* **Base escape shells ($d \ge 3$) and multiscale cube averages.** At a good
  block at level $0$, at most $5$ obstacles lie within radius $16$; since $2d \ge 6$
  disjoint axial rays leave a free representative, at least one ray reaches an
  empty shell in radii $4$ through $9$, connecting neighboring level $0$
  representatives across two shell faces with squared difference controlled by
  local free-edge Dirichlet energy ([`Chart.base_diff`](../Toth34/Shell.lean#L165)).
  At each higher scale $j \ge 1$, the coarse value averages the values at level
  $j - 1$ over a cube of side $2B + 1$ shifted away from any bad child
  ([`Toth34/Shift.lean`](../Toth34/Shift.lean),
  [`Toth34/LevelsGrid.lean`](../Toth34/LevelsGrid.lean)). Joining two adjacent
  good cubes by two-face coordinate paths of length at most $20B$
  ([`Toth34/Rect.lean`](../Toth34/Rect.lean)) averages over
  $(2B + 1)^d \ge B^3$ translates while keeping single-step edge overlap
  bounded by $81^4$, contracting the amplitude coefficient (multiplying
  $\sqrt{E}$) by $1 / 16$ per scale ([`Toth34/Averaging.lean`](../Toth34/Averaging.lean)).
* **Common top-level value and wide-set summation.** Lifting any free point $y$
  within radius $R$ of a regular center $x$ to the universal cover and stepping
  up to the top-level average $z$ at the lattice origin yields a single common
  reference value $z \in [0, 1]$ for all regular centers simultaneously
  ([`Chart.terminal`](../Toth34/Anchor.lean#L109)). When summing $\lvert W(y) - z \rvert^2$
  over any wide set $A$, applying Cauchy–Schwarz across scales turns the
  weight at level $j$ into $(1 / 16)^j$, which beats the wide-set edge-multiplicity
  growth $8^j$ with ratio $8 / 16 = 1 / 2$, giving
  $\sum_{x \in A} a(x)^2 \le \mathrm{budget}(B, n) D(W) \le \beta D(W)$ in
  [`Chart.osc_sum`](../Toth34/SumOsc.lean#L65) independently of the torus volume.
* **Concentration and sparsity of random pins and samples.** Using variance
  bounds for Bernoulli counts ([`Toth34/MarkCount.lean`](../Toth34/MarkCount.lean))
  and collision bounds at scale $h = \lfloor H / 2 \rfloor$
  ([`Toth34/Scatter.lean`](../Toth34/Scatter.lean),
  [`Toth34/Volume.lean`](../Toth34/Volume.lean)), [`scales`](../Toth34/Fitting.lean#L30)
  and [`Chart.fits`](../Toth34/Fitting.lean#L76) verify $R \le N$ and all
  finite-volume spatial hypotheses (`Room` and `Spatial.Fits`) for every
  sufficiently large integer side length $N$.

## 7. Global parameter profile, continuous-time limit, and final assembly

In [`profile_exists`](../Toth34/Powers.lean#L77), we fix $B$ as above and choose
a single sufficiently large power $t = B^k$ once and for all, setting

```math
p = t^{-100}, \quad \delta = t^{-104}, \quad u = t^{110}, \quad R = t^{111}, \quad \beta = t^2, \quad \varepsilon = t^{-110}.
```

Then $R / u = t \ge 4096$, $\mathrm{budget}(B, 111k) \le t^2$,
$\mathrm{risk}(B, R, p) \le t^{-110} = \varepsilon$, $4096 \delta \le p$, and

```math
40 \frac{\beta}{u} + 6\left(\varepsilon + \frac{1}{u}\right) = 40 t^{-108} + 12 t^{-110} \le \frac{t^{-104}}{8} = \frac{\delta}{8},
```

fixing $m_{\star}$ and $N_0 = 1024 m_{\star} / \delta$ independently of both $s$ and $N$.

For every real time $s \ge 8u$ and every sufficiently large integer side length
$N = L + 3$, subdividing each of the $b = \lceil 16s \rceil + 1$ time layers
into $h + 1$ equal bins produces $J = b(h + 1)$ complete sweeps in which each
bond occupancy bit is an independent Bernoulli($1 - e^{-s/J}$) variable derived
directly from the continuous-time Poisson clock space
([`Toth34/EqualBins.lean`](../Toth34/EqualBins.lean),
[`Toth34/PoissonVoid.lean`](../Toth34/PoissonVoid.lean),
[`Toth34/PoissonInputs.lean`](../Toth34/PoissonInputs.lean)). For all large $h$,
the step probability satisfies $s / (2J) \le \lambda \le s / J$, $2 M \lambda \le \delta / 16$,
and $n = \lceil u / \lambda \rceil$ fits two disjoint $n$-sweep windows inside
one period ($2n \le J$) around every test phase. Applying `Pace.pair` yields the
uniform bound $1 / (2 N_0)$ for every sufficiently fine mesh. Since all finitely
many Poisson ring times on the torus are almost surely distinct, the discrete
ordered edge word agrees eventually with the exact Poisson edge word as
$h \to \infty$ ([`Toth34/ClockTimes.lean`](../Toth34/ClockTimes.lean),
[`Toth34/ClockMesh.lean`](../Toth34/ClockMesh.lean),
[`Toth34/MeshOrder.lean`](../Toth34/MeshOrder.lean)), transferring the lower
bound $1 / (2 N_0)$ to `pairProb d s L` via dominated convergence
([`Torus.convergence`](../Toth34/Physical.lean#L111),
[`physical_lower`](../Toth34/MeshTime.lean#L83)).

Finally, [`torus_estimates`](../Toth34/Conclusion.lean#L17) applies the spatial
and mesh estimates to the actual periodic torus graph (`Toth34/Network.lean`)
for $3 \le d \le 4$, and [`three_dimensions`](../Solution.lean#L33) and
[`four_dimensions`](../Solution.lean#L36) specialize it to $d = 3$ and $d = 4$,
concluding both unconditional existence theorems.

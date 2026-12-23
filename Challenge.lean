module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.PiLex

/-!
# Random interchange in dimensions three and four

Consider the random interchange process on `ℤ^d` with unit cycle weight and an
independent rate-one Poisson clock on each undirected nearest-neighbor bond.
At a fixed positive time `s`, we freeze the permutation obtained by applying
all swaps over `[0, s]` in chronological order and iterate that single
realization without resampling the clocks. The finite tori have side lengths
`L + 3` for all `L : ℕ`. The main existence statements assert positivity of
both the infinite-cycle probability at the lattice origin and the lower limit
of the two-point cycle-sharing probability on the periodic tori; they do not
assert almost-sure existence somewhere on the lattice or identify a critical
time.
-/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Toth34

/-- The point `x` does not return to itself during the first `a` positive iterates of `π`. -/
def Long {X : Type} (π : X → X) (x : X) (a : ℕ) : Prop :=
  ∀ i < a, π^[i+1] x ≠ x

/-- The set of sites in `V` reached from `x` under nonnegative iterates of `π`. -/
def orbitIn {X : Type} (V : Finset X) (π : X → X) (x : X) : Finset X :=
  V.filter fun y => ∃ n : ℕ, π^[n] x = y

/-- The probability that two independent uniform sites in `V` lie in the same cycle
of a permutation preserving `V`, including the diagonal. -/
def pairMass {X : Type} (V : Finset X) (π : X → X) : ℝ :=
  (∑ x ∈ V, ((orbitIn V π x).card : ℝ)) / (V.card : ℝ)^2

/-- A vertex of the `d`-dimensional integer lattice `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- A base vertex and a positive coordinate direction, representing each undirected
nearest-neighbor bond once. -/
abbrev Edge (d : ℕ) := Site d × Fin d

/-- A ring count paired with an infinite sequence of relative times on `[0, 1]`;
only entries with indices below the count are used. -/
abbrev Clock := ℕ × (ℕ → unitInterval)

/-- An assignment of a clock to every undirected lattice bond over a single time interval. -/
abbrev Layer (d : ℕ) := Edge d → Clock

/-- An infinite sequence of time layers, of which only the first `pieces s` layers act during `[0, s]`. -/
abbrev Sample (d : ℕ) := ℕ → Layer d

/-- A bond together with the index of a potential clock ring within a single layer. -/
abbrev Tick (d : ℕ) := Edge d × ℕ

/-- The number of equal time layers subdividing `[0, s]`, chosen so that each bond rings
in a given layer with probability at most `1/16`. -/
def pieces (s : ℝ) : ℕ := ⌈16 * s⌉₊ + 1
/-- For positive `s`, the common layer duration and Poisson mean on each bond within one layer. -/
def rate (s : ℝ) : ℝ≥0 := (s / pieces s).toNNReal

/-- The product law of a Poisson ring count and independent uniform relative times on `[0, 1]`
for one bond in one layer. -/
def clockLaw (s : ℝ) : Measure Clock :=
  (poissonMeasure (rate s)).prod (Measure.infinitePi fun _ : ℕ => volume)

/-- The product of single-bond clock laws over all positive-direction bonds of the lattice. -/
def layerLaw (d : ℕ) (s : ℝ) : Measure (Layer d) := Measure.infinitePi fun _ => clockLaw s
/-- The product measure over independent time layers, driving both the finite-torus
permutations and the infinite-volume limit. -/
def law (d : ℕ) (s : ℝ) : Measure (Sample d) := Measure.infinitePi fun _ => layerLaw d s

/-- The lower endpoint of the centered interval of `L + 3` integer representatives. -/
def lo (L : ℕ) : ℤ := -(((L + 3) / 2 : ℕ) : ℤ)
/-- The inclusive upper endpoint of the centered interval of `L + 3` integer representatives. -/
def hi (L : ℕ) : ℤ := lo L + L + 2

/-- The centered box of integer representatives for the periodic torus of side length `L + 3`. -/
def sites (d L : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ => Finset.Icc (lo L) (hi L)

/-- The set of torus bond labels, pairing each representative vertex with each positive
coordinate direction. -/
def bonds (d L : ℕ) : Finset (Edge d) := sites d L ×ˢ Finset.univ

/-- One positive step in the cyclic interval of representatives, wrapping the upper endpoint
back to the lower endpoint. -/
def nextCoord (L : ℕ) (z : ℤ) : ℤ := if z = hi L then lo L else z + 1

variable {d : ℕ}

/-- The second endpoint of a torus bond under periodic boundary conditions. -/
def endpoint (L : ℕ) (e : Edge d) : Site d :=
  fun i => if i = e.2 then nextCoord L (e.1 i) else e.1 i

/-- The finite set of all realized clock rings on an edge family `F` during one layer. -/
def ticks (F : Finset (Edge d)) (c : Layer d) : Finset (Tick d) :=
  F.biUnion fun e => (Finset.range (c e).1).image fun i => (e, i)

/-- Lexicographic ordering key that sorts rings by relative time and breaks ties
deterministically by edge and index. -/
def key (c : Layer d) (t : Tick d) : unitInterval ×ₗ Lex (Site d) ×ₗ Fin d ×ₗ ℕ :=
  toLex ((c t.1).2 t.2, toLex (toLex t.1.1, toLex (t.1.2, t.2)))

/-- The total order on clock rings induced by `key`. -/
@[instance_reducible] def tickOrder (c : Layer d) : LinearOrder (Tick d) :=
  LinearOrder.lift' (key c) (by
    intro a b h
    let restore : unitInterval ×ₗ Lex (Site d) ×ₗ Fin d ×ₗ ℕ → Tick d := fun k =>
      let x := ofLex (ofLex k).2
      let y := ofLex x.2
      ((ofLex x.1, y.1), y.2)
    exact congrArg restore h)

/-- All realized clock rings on a finite edge set `F` in chronological order,
retaining repeated edges. -/
def word (F : Finset (Edge d)) (c : Layer d) : List (Tick d) :=
  letI : LinearOrder (Tick d) := tickOrder c
  (ticks F c).sort (fun a b => (tickOrder c).le a b)

/-- The position reached from `x` after applying the listed transpositions from left to right. -/
def run (f : Edge d → Site d) (w : List (Tick d)) (x : Site d) : Site d :=
  w.foldl (fun y t => Equiv.swap t.1.1 (f t.1) y) x

/-- The positive unit basis vector in coordinate `i`. -/
def step (i : Fin d) : Site d := fun j => if j = i then 1 else 0
/-- The second endpoint of a lattice bond without periodic wraparound. -/
def tip (e : Edge d) : Site d := e.1 + step e.2

/-- Every bond carrying at least one ring in the layer has either both endpoints in `S`
or neither endpoint in `S`. -/
def ClosedLayer (c : Layer d) (S : Finset (Site d)) : Prop :=
  ∀ e : Edge d, 0 < (c e).1 → (e.1 ∈ S ↔ tip e ∈ S)

/-- All positive-direction lattice bonds whose base vertex lies in `S`. -/
def localEdges (S : Finset (Site d)) : Finset (Edge d) := S ×ˢ Finset.univ
/-- The chronological composition of active transpositions on `localEdges S`, which
includes every active bond meeting a closed finite set `S`. -/
def localRun (S : Finset (Site d)) (c : Layer d) : Site d → Site d :=
  run tip (word (localEdges S) c)

/-- The chronological composition of all active torus transpositions starting from the
identity permutation, fixing all sites outside `sites d L`. -/
def box (s : ℝ) (L : ℕ) (ω : Sample d) (x : Site d) : Site d :=
  (List.range (pieces s)).foldl
    (fun y i => run (endpoint L) (word (bonds d L) (ω i)) y) x

/-- The stabilized image of `x` along growing tori, defaulting to the identity on the
null set where stabilization fails. -/
def lattice (s : ℝ) (ω : Sample d) (x : Site d) : Site d :=
  if h : ∃ y, ∀ᶠ L in atTop, box s L ω x = y then h.choose else x

/-- The point `x` never returns to itself under any positive iterate of `π`; for a
bijection this means that `x` lies on an infinite cycle. -/
def InfiniteAt {X : Type} (π : X → X) (x : X) : Prop :=
  ∀ i : ℕ, π^[i+1] x ≠ x

/-- The probability that the origin does not return during the first `a` positive iterates
on the torus of side length `L + 3`. -/
def torusTail (d : ℕ) (s : ℝ) (a L : ℕ) : ℝ :=
  (law d s).real {ω | Long (box s L ω) 0 a}

/-- The probability that the origin does not return during the first `a` positive iterates
on the integer lattice. -/
def latticeTail (d : ℕ) (s : ℝ) (a : ℕ) : ℝ :=
  (law d s).real {ω | Long (lattice s ω) 0 a}

/-- The probability that the origin never returns under iteration of the lattice permutation. -/
def theta (d : ℕ) (s : ℝ) : ℝ := (law d s).real {ω | InfiniteAt (lattice s ω) 0}

/-- The expected proportion of ordered vertex pairs lying in a common cycle on the torus
of side length `L + 3`. -/
def pairProb (d : ℕ) (s : ℝ) (L : ℕ) : ℝ :=
  ∫ ω, pairMass (sites d L) (box s L ω) ∂law d s

/-- Probability normalization of `law d s`, coordinatewise measurability of `lattice`, and
almost-sure bijectivity with eventual agreement of every finite iterate along growing tori. -/
def Construction (d : ℕ) (s : ℝ) : Prop :=
  IsProbabilityMeasure (law d s) ∧
  (∀ x, Measurable (fun ω : Sample d => lattice s ω x)) ∧
  (∀ᵐ ω ∂law d s, Function.Bijective (lattice s ω) ∧
    ∀ x n, ∀ᶠ L in atTop, (box s L ω)^[n] x = (lattice s ω)^[n] x)

/-- Convergence of the finite-torus return tail to the lattice tail along all integer
side lengths at each fixed cutoff `a`, followed by convergence of the lattice tail to
`theta d s` as `a` tends to infinity. -/
def Limits (d : ℕ) (s : ℝ) : Prop :=
  (∀ a, Tendsto (torusTail d s a) atTop (𝓝 (latticeTail d s a))) ∧
  Tendsto (latticeTail d s) atTop (𝓝 (theta d s))

/-- Existence of a finite positive time threshold `s₀` such that at every real time `s ≥ s₀`,
the infinite-volume construction and tail limits hold and both `theta d s` and the lower
limit of `pairProb d s` along all integer side lengths are strictly positive. -/
def Existence (d : ℕ) : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
    Construction d s ∧ Limits d s ∧ 0 < theta d s ∧
    0 < liminf (pairProb d s) atTop

/-- Deterministic cutoff inequality: any site returning within `a` steps reaches at most `a`
vertices, even for an arbitrary self-map. -/
theorem pairMass_le_tail {X : Type} (V : Finset X) (π : X → X) (a : ℕ) :
    pairMass V π ≤ (a : ℝ) / V.card +
      ((V.filter fun x => Long π x a).card : ℝ) / V.card := by
  sorry

/-- For `d ≤ 4` and `s > 0`, establishes the infinite-volume construction and tail limits,
the independent mean-`s` Poisson law of total bond ring counts, the exact probability of
every chronologically ordered edge word on a finite edge family, and the torus cardinalities
and finite permutation properties. -/
theorem clock_construction (d : ℕ) (hd : d ≤ 4) (s : ℝ) (hs : 0 < s) :
    Construction d s ∧ Limits d s ∧
    MeasurePreserving (fun ω : Sample d => fun e => ∑ i ∈ Finset.range (pieces s), (ω i e).1)
      (law d s) (Measure.infinitePi fun _ : Edge d => poissonMeasure s.toNNReal) ∧
    (∀ F : Finset (Edge d), ∀ w : List (Edge d), (∀ e ∈ w, e ∈ F) →
      (law d s).real {ω | (List.range (pieces s)).flatMap
        (fun i => (word F (ω i)).map Prod.fst) = w} =
        Real.exp (-(F.card:ℝ)*s) * s^w.length / w.length.factorial) ∧
    (∀ L, (sites d L).card = (L+3)^d ∧ (bonds d L).card = (L+3)^d * d) ∧
    (∀ L, ∀ ω : Sample d, Function.Bijective (box s L ω) ∧
      ∀ x ∉ sites d L, box s L ω x = x) := by
  sorry

/-- Almost surely, every layer has distinct timestamps and acts bijectively by chronological
local transpositions on every finite closed set containing the starting site, and the
composition of all layer actions equals the infinite-volume lattice permutation. -/
theorem lattice_action (d : ℕ) (hd : d ≤ 4) (s : ℝ) (hs : 0 < s) :
    ∀ᵐ ω ∂law d s, ∃ P : ℕ → Site d → Site d,
      (∀ i, Function.Injective (fun t : Tick d => (ω i t.1).2 t.2) ∧ Function.Bijective (P i) ∧
        ∀ x, (∃ S, x ∈ S ∧ ClosedLayer (ω i) S) ∧
          ∀ S, x ∈ S → ClosedLayer (ω i) S → P i x = localRun S (ω i) x) ∧
      ∀ x, lattice s ω x = (List.range (pieces s)).foldl (fun y i => P i y) x := by
  sorry

/-- Expresses `pairProb d s L` as the expected sum of squared cycle-volume fractions over
distinct cycles, counting each cycle (including fixed points) once. -/
theorem cycle_fraction (d L : ℕ) (s : ℝ) :
    pairProb d s L = ∫ ω, ∑ C ∈ (sites d L).image (orbitIn (sites d L) (box s L ω)),
      ((C.card:ℝ) / ((L+3 : ℕ):ℝ)^d)^2 ∂law d s := by
  sorry

/-- For `1 ≤ d ≤ 4` and `s > 0`, bounds the torus pair probability by a short-cycle term plus
the origin return tail, and transfers its lower limit to an upper bound by `theta d s`. -/
theorem finite_to_infinite (d : ℕ) (hd : 0 < d) (h4 : d ≤ 4) (s : ℝ) (hs : 0 < s) :
    (∀ a L : ℕ, pairProb d s L ≤ (a : ℝ) / (sites d L).card + torusTail d s a L) ∧
    liminf (pairProb d s) atTop ≤ theta d s := by
  sorry

/-- Unconditional existence of infinite and macroscopic cycles at all sufficiently large
fixed real times in dimension three. -/
theorem three_dimensions : Existence 3 := by
  sorry

/-- Unconditional existence of infinite and macroscopic cycles at all sufficiently large
fixed real times in dimension four. -/
theorem four_dimensions : Existence 4 := by
  sorry

end Toth34

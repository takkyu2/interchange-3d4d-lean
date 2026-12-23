module

public import Toth34.Cycles
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.PiLex

/-!
# The clock construction in dimensions three and four

Adapted from `Toth/Model.lean` in `square-interchange-lean` (Apache-2.0).
The time `s` is fixed before taking a volume limit along all integer torus side
lengths `L + 3`, with one rate-one Poisson clock per undirected nearest-neighbor
bond and the same clock realization reused across all iterates.
-/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Toth34

abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Edge (d : ℕ) := Site d × Fin d
abbrev Clock := ℕ × (ℕ → unitInterval)
abbrev Layer (d : ℕ) := Edge d → Clock
abbrev Sample (d : ℕ) := ℕ → Layer d
abbrev Tick (d : ℕ) := Edge d × ℕ

/-- Fixed number of intervals, so each edge is active with probability ≤ 1/16. -/
def pieces (s : ℝ) : ℕ := ⌈16 * s⌉₊ + 1
def rate (s : ℝ) : ℝ≥0 := (s / pieces s).toNNReal

/-- Independent count and uniform relative times. Only the first count entries are used. -/
def clockLaw (s : ℝ) : Measure Clock :=
  (poissonMeasure (rate s)).prod (Measure.infinitePi fun _ : ℕ => volume)

def layerLaw (d : ℕ) (s : ℝ) : Measure (Layer d) := Measure.infinitePi fun _ => clockLaw s
def law (d : ℕ) (s : ℝ) : Measure (Sample d) := Measure.infinitePi fun _ => layerLaw d s

def lo (L : ℕ) : ℤ := -(((L + 3) / 2 : ℕ) : ℤ)
def hi (L : ℕ) : ℤ := lo L + L + 2

def sites (d L : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ => Finset.Icc (lo L) (hi L)

def bonds (d L : ℕ) : Finset (Edge d) := sites d L ×ˢ Finset.univ

def nextCoord (L : ℕ) (z : ℤ) : ℤ := if z = hi L then lo L else z + 1

variable {d : ℕ}

def endpoint (L : ℕ) (e : Edge d) : Site d :=
  fun i => if i = e.2 then nextCoord L (e.1 i) else e.1 i

def ticks (F : Finset (Edge d)) (c : Layer d) : Finset (Tick d) :=
  F.biUnion fun e => (Finset.range (c e).1).image fun i => (e, i)

def key (c : Layer d) (t : Tick d) : unitInterval ×ₗ Lex (Site d) ×ₗ Fin d ×ₗ ℕ :=
  toLex ((c t.1).2 t.2, toLex (toLex t.1.1, toLex (t.1.2, t.2)))

@[instance_reducible] def tickOrder (c : Layer d) : LinearOrder (Tick d) :=
  LinearOrder.lift' (key c) (by
    intro a b h
    let restore : unitInterval ×ₗ Lex (Site d) ×ₗ Fin d ×ₗ ℕ → Tick d := fun k =>
      let x := ofLex (ofLex k).2
      let y := ofLex x.2
      ((ofLex x.1, y.1), y.2)
    exact congrArg restore h)

def word (F : Finset (Edge d)) (c : Layer d) : List (Tick d) :=
  letI : LinearOrder (Tick d) := tickOrder c
  (ticks F c).sort (fun a b => (tickOrder c).le a b)

def run (f : Edge d → Site d) (w : List (Tick d)) (x : Site d) : Site d :=
  w.foldl (fun y t => Equiv.swap t.1.1 (f t.1) y) x

def box (s : ℝ) (L : ℕ) (ω : Sample d) (x : Site d) : Site d :=
  (List.range (pieces s)).foldl
    (fun y i => run (endpoint L) (word (bonds d L) (ω i)) y) x

/-- The fallback only affects the exceptional set. -/
def lattice (s : ℝ) (ω : Sample d) (x : Site d) : Site d :=
  if h : ∃ y, ∀ᶠ L in atTop, box s L ω x = y then h.choose else x

def InfiniteAt {X : Type} (π : X → X) (x : X) : Prop :=
  ∀ i : ℕ, π^[i+1] x ≠ x

def torusTail (d : ℕ) (s : ℝ) (a L : ℕ) : ℝ :=
  (law d s).real {ω | Long (box s L ω) 0 a}

def latticeTail (d : ℕ) (s : ℝ) (a : ℕ) : ℝ :=
  (law d s).real {ω | Long (lattice s ω) 0 a}

def theta (d : ℕ) (s : ℝ) : ℝ := (law d s).real {ω | InfiniteAt (lattice s ω) 0}

def pairProb (d : ℕ) (s : ℝ) (L : ℕ) : ℝ :=
  ∫ ω, pairMass (sites d L) (box s L ω) ∂law d s

def Construction (d : ℕ) (s : ℝ) : Prop :=
  IsProbabilityMeasure (law d s) ∧
  (∀ x, Measurable (fun ω : Sample d => lattice s ω x)) ∧
  (∀ᵐ ω ∂law d s, Function.Bijective (lattice s ω) ∧
    ∀ x n, ∀ᶠ L in atTop, (box s L ω)^[n] x = (lattice s ω)^[n] x)

def Limits (d : ℕ) (s : ℝ) : Prop :=
  (∀ a, Tendsto (torusTail d s a) atTop (𝓝 (latticeTail d s a))) ∧
  Tendsto (latticeTail d s) atTop (𝓝 (theta d s))

def Existence (d : ℕ) : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
    Construction d s ∧ Limits d s ∧ 0 < theta d s ∧
    0 < liminf (pairProb d s) atTop

end Toth34

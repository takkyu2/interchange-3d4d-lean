module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Classical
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

theorem short_card {X : Type} (V : Finset X) (π : X → X) (x : X) (a : ℕ)
    (h : ¬ Long π x a) : (orbitIn V π x).card ≤ a := by
  unfold Long at h
  push Not at h
  obtain ⟨i, hi, hr⟩ := h
  have hp : Function.IsPeriodicPt π (i+1) x := hr
  have sub : orbitIn V π x ⊆ (Finset.range (i+1)).image (fun n => π^[n] x) := by
    intro y hy
    obtain ⟨n, rfl⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_image.mpr ⟨n % (i+1), Finset.mem_range.mpr (Nat.mod_lt n (Nat.succ_pos _)),
      hp.iterate_mod_apply n⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans
    ((Finset.card_range _).le.trans hi))

theorem pairMass_le_tail {X : Type} (V : Finset X) (π : X → X) (a : ℕ) :
    pairMass V π ≤ (a : ℝ) / V.card +
      ((V.filter fun x => Long π x a).card : ℝ) / V.card := by
  by_cases h : V.card = 0
  · simp [pairMass, h]
  have hv : (0 : ℝ) < V.card := by exact_mod_cast Nat.pos_of_ne_zero h
  have b : (∑ x ∈ V, ((orbitIn V π x).card : ℝ)) ≤
      ∑ x ∈ V, ((a : ℝ) + if Long π x a then (V.card : ℝ) else 0) := by
    refine Finset.sum_le_sum fun x _ => ?_
    split
    · exact le_add_of_nonneg_of_le (by positivity) (by
        exact_mod_cast Finset.card_filter_le V (fun y => ∃ n : ℕ, π^[n] x = y))
    · rename_i hx
      rw [add_zero]
      exact_mod_cast short_card V π x a hx
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at b
  unfold pairMass
  rw [div_le_iff₀ (by positivity)]
  apply b.trans
  field_simp
  exact le_of_eq (by ring)

end Toth34

module

public import Toth34.Thin

/-! Sampling a fixed number of uniform sites with replacement. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers

variable {X : Type} [DecidableEq X] [Fintype X] [Nonempty X]

def uniform (X : Type) [Fintype X] [Nonempty X] : Law X where
  mass _ := 1 / vol X
  nonneg _ := div_nonneg zero_le_one (vol_pos X).le
  norm := by rw [sum_const,nsmul_eq_mul,card_univ]; exact mul_div_cancel₀ _ (vol_pos X).ne'

omit [DecidableEq X] in
theorem uniform_E (f : X → ℝ) : (uniform X).E f = (∑ x, f x) / vol X := by
  simp [Law.E,uniform,← sum_mul,div_eq_mul_inv,mul_comm]

def samples (X : Type) [Fintype X] [Nonempty X] (m : ℕ) :=
  joint fun _ : Fin m => uniform X

def sampleSet {m : ℕ} (f : Fin m → X) := univ.image f

theorem sample_prob (m : ℕ) (Z : Finset X) :
    (samples X m).prob (fun f => sampleSet f ⊆ Z) = (Z.card / vol X)^m := by
  have e (f : Fin m → X) : ind (sampleSet f ⊆ Z) = ∏ i, ind (f i ∈ Z) := by
    simp [ind_forall,sampleSet,subset_iff]
  have u : (uniform X).E (fun x => ind (x ∈ Z)) = Z.card / vol X := by
    rw [uniform_E]
    congr 1
    have h : univ.filter (fun x => x ∈ Z) = Z := by ext; simp
    calc
      _ = ∑ x ∈ univ.filter (fun x => x ∈ Z), (1 : ℝ) := by
        rw [sum_filter]
        exact sum_congr rfl fun x _ => by by_cases hx : x ∈ Z <;> simp [hx]
      _ = _ := by simp [h]
  rw [Law.prob]
  simp_rw [e]
  rw [samples,joint_prod _ (fun _ x => ind (x ∈ Z))]
  simp [u,div_pow]

def Eligible (a : Levels) (sp : Finset X → Prop) (T : Finset X) :=
  sp T ∧ T.card = a.m

def FewExceptions (a : Levels) (sp : Finset X → Prop) :=
  (samples X a.m).prob (fun f => ¬ Eligible a sp (sampleSet f)) ≤ a.δ^a.m / 2

def sampleTest (a : Levels) (sp : Finset X → Prop) (Z : Finset X) (f : Fin a.m → X) :=
  ind (Eligible a sp (sampleSet f) ∧ sampleSet f ⊆ Z)

theorem sample_lower (a : Levels) (sp : Finset X → Prop) (few : FewExceptions a sp)
    (Z : Finset X) :
    ind (¬(Z.card : ℝ) ≤ a.δ * vol X) * (a.δ ^ a.m / 2) ≤
      (samples X a.m).E (sampleTest a sp Z) := by
  by_cases h : (Z.card : ℝ) ≤ a.δ * vol X
  · simp only [h,not_true_eq_false,ind_false,not_false_eq_true,zero_mul]
    exact Law.nonneg_E _ fun _ => (ind_mem _).1
  rw [ind_true h,one_mul]
  have e : (samples X a.m).prob (fun f => sampleSet f ⊆ Z) ≤
      (samples X a.m).E (sampleTest a sp Z) +
      (samples X a.m).prob (fun f => ¬ Eligible a sp (sampleSet f)) := by
    rw [Law.prob,Law.prob,← Law.add]
    apply Law.mono
    intro f
    by_cases t : Eligible a sp (sampleSet f)
    · simp [sampleTest,t]
    simp [sampleTest,t,(ind_mem _).2]
  rw [sample_prob] at e
  have hl : a.δ ≤ Z.card / vol X := (le_div_iff₀ (vol_pos _)).mpr (not_le.mp h).le
  exact le_trans (by linarith : a.δ ^ a.m / 2 ≤ a.δ ^ a.m - a.δ ^ a.m / 2)
    (sub_le_iff_le_add.mpr ((pow_le_pow_left₀ a.pos.le hl _).trans
      (e.trans (add_le_add le_rfl few))))

namespace Deck
variable {I : Type} [DecidableEq I] [Fintype I] (D : Deck I X)
  (a : Levels) (sp : Finset X → Prop)

theorem improve (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (few : FewExceptions a sp) (one : D.OnePoint a sp)
    (N : ℝ) (hn : a.N₀ ≤ N) (hv : N ≤ vol X) (hq : D.q a N ≤ a.δ / 8) :
    D.q a N < a.δ / 8 := by
  let M := pinLaw X D.first N
  let Z (R : Finset (I × X)) (w : I → Bool) := slice D.first (D.openSet R w)
  have h : D.q a N * (a.δ ^ a.m / 2) ≤
      M.E (fun R => D.clock.E fun w => (samples X a.m).E (sampleTest a sp (Z R w))) := by
    rw [q,← Law.mul_const]
    apply Law.mono
    intro R
    rw [Law.prob,← Law.mul_const]
    exact Law.mono _ fun w => sample_lower a sp few (Z R w)
  have e : D.q a N * (a.δ ^ a.m / 2) ≤ (a.δ/2)^a.m := by
    refine h.trans ?_
    simp_rw [Law.swap D.clock (samples X a.m) (fun w => sampleTest a sp (Z _ w))]
    rw [Law.swap M (samples X a.m),← (samples X a.m).const ((a.δ/2)^a.m)]
    apply Law.mono
    intro f
    by_cases t : Eligible a sp (sampleSet f)
    · simp only [sampleTest,t,true_and]
      exact D.small_misses a sp size one N hn hv hq _ t.1 t.2
    simp [sampleTest,t]
    exact pow_nonneg (by linarith [a.pos]) _
  apply lt_of_le_of_lt _ a.moment
  apply le_of_mul_le_mul_right _ (show 0 < a.δ ^ a.m / 2 from half_pos (pow_pos a.pos _))
  refine e.trans_eq ?_
  rw [show a.δ/2 = 1/2*a.δ by ring,mul_pow]
  ring

end Deck
end Toth34

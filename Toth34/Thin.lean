module

public import Toth34.AddPins

/-! A thinning representation for the one-point bound. The power test keeps every original mark. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers Route
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  [Nonempty X]

theorem thin_pins (X : Type) [DecidableEq X] [Fintype X] [Nonempty X] (i : I)
    {K N : ℝ} (hk : 0 ≤ K) (hs : 2*K ≤ vol X) (h : K ≤ N) (hv : N ≤ vol X) :
    ∃ A : Law (Finset (I × X)), A.union (pinLaw X i K) = pinLaw X i N := by
  have v := vol_pos X
  have d := sub_pos.mpr (show K < vol X by linarith)
  let t := (N-K)/(vol X-K)
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h) d.le
  have t1 : t ≤ 1 := (div_le_iff₀ d).mpr (by linarith)
  let r (x : I × X) := if x.1 = i then Law.coin t else Law.coin 0
  refine ⟨marks r,?_⟩
  rw [pin_marks,pin_marks]
  apply marks_union
  intro x
  by_cases e : x.1 = i
  case neg => simp [field,r,e,Law.coin]
  have j := Law.coin_false (div_nonneg hk v.le) ((div_le_iff₀ v).mpr (by linarith : K ≤ 1 * vol X))
  have l := Law.coin_false (div_nonneg (hk.trans h) v.le)
    ((div_le_iff₀ v).mpr (by linarith : N ≤ 1 * vol X))
  simp only [r,field,e,ite_true,j,l,Law.coin_false t0 t1]
  unfold t
  field_simp
  ring

namespace Deck
variable (D : Deck I X) (a : Levels) (sp : Finset X → Prop)

theorem small_misses (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (one : D.OnePoint a sp) (N : ℝ) (hn : a.N₀ ≤ N) (hv : N ≤ vol X)
    (hq : D.q a N ≤ a.δ / 8) (T : Finset X) (ht : sp T) (hm : T.card = a.m) :
    (pinLaw X D.first N).E (fun R => D.clock.prob
      (fun w => T ⊆ slice D.first (D.openSet R w))) ≤ (a.δ/2)^a.m := by
  have ne : T.Nonempty := card_pos.mp (hm.symm ▸ a.mpos)
  have hi := D.bootstrap a sp size one N hq
  have s := size T ht
  rw [hm] at s
  obtain ⟨A,hA⟩ := thin_pins X D.first a.N_pos.le s hn hv
  have e : A.union (pinLaw X D.first (Levels.count T.card a.δ)) = pinLaw X D.first N := by
    rw [hm]; exact hA
  have h := one ∅ D.first T a.δ A ht ne le_rfl a.δ_le
  dsimp only at h
  rw [e] at h
  have hbad : (pinLaw X D.first N).E (fun R => D.clock.prob
      (fun w => ¬ D.Good a (∅ ∪ face D.first T ∪ R) w)) ≤ a.δ / 8 := by
    refine le_trans ?_ hq
    exact Law.mono _ fun R => Law.prob_mono _ fun w => mt (D.good_mono subset_union_right)
  have r := D.miss_bound _ _ _ ⟨_,pin_marks _ _⟩ (h hbad fun U => hi _)
  rw [card_face,hm] at r
  simp only [Wiring.miss,empty_union,face_sub] at r
  exact r

end Deck
end Toth34

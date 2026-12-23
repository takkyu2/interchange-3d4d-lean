module

public import Toth34.Moment

/-! Continuation down from the fully pinned law, with real mean pin count. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers Ports Route
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  [Nonempty X]

namespace Readers.Law
theorem full {Ω : Type*} [Fintype Ω] (p : Law Ω) {A : Ω → Prop}
    (h : p.prob A = 1) {x : Ω} (hx : 0 < p.mass x) : A x := by
  by_contra hn
  have h' : p.prob A < p.E (fun _ => 1) := by
    apply sum_lt_sum
    · exact fun i _ => mul_le_mul_of_nonneg_left (ind_mem _).2 (p.nonneg _)
    exact ⟨x,mem_univ _,by simp [hn,hx]⟩
  rw [h,p.const] at h'
  exact lt_irrefl _ h'

theorem continuous_coin (b : Bool) : Continuous fun t => (coin t).mass b := by
  cases b
  · exact continuous_const.sub
      (continuous_const.max (continuous_const.min continuous_id))
  exact continuous_const.max (continuous_const.min continuous_id)
end Readers.Law

omit [Nonempty X] in
theorem continuous_pins (i : I) (f : Finset (I × X) → ℝ) :
    Continuous fun n => (pinLaw X i n).E f := by
  simp_rw [pin_E,chooseSet,marks_E]
  unfold Law.E
  apply continuous_finsetSum
  intro r _
  apply Continuous.mul _ continuous_const
  apply continuous_finsetProd
  intro j _
  exact (Law.continuous_coin _).comp (continuous_id.div_const _)

theorem full_set {T : Finset X} (h : 0 < (chooseSet X (vol X / vol X)).mass T) :
    T = univ := by
  apply eq_univ_of_forall
  intro x
  rw [div_self (vol_pos X).ne'] at h
  exact Law.full _ (choose_mem zero_le_one le_rfl x) h

namespace Deck

variable (D : Deck I X) (a : Levels) (sp : Finset X → Prop)

theorem all_pinned : D.q a (vol X) = 0 := by
  rw [q,pin_E,← (chooseSet X (vol X / vol X)).const 0]
  apply Law.congr_on
  intro T ht
  rw [full_set ht,Law.prob,← D.clock.const 0]
  apply Law.congr
  intro w
  apply ind_false
  apply not_not.mpr
  have he : slice D.first (D.openSet (face D.first univ) w) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    apply mem_dead.mp ((in_slice _ _ _).mp hx)
    exact pin_live _ (by simp)
  rw [Good,he,card_empty,Nat.cast_zero]
  exact mul_nonneg a.pos.le (vol_pos X).le

theorem continuation (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (few : FewExceptions a sp) (one : D.OnePoint a sp)
    (hv : a.N₀ ≤ vol X) : D.q a a.N₀ < a.δ/8 := by
  by_contra! h
  have hc : Continuous (D.q a) := continuous_pins _ _
  have he : a.δ/8 ∈ Set.Icc (D.q a (vol X)) (D.q a a.N₀) :=
    ⟨by rw [D.all_pinned]; linarith [a.pos],h⟩
  obtain ⟨n,⟨hn,hv'⟩,en⟩ := intermediate_value_Icc' hv hc.continuousOn he
  exact (D.improve a sp size few one n hn hv' en.le).ne en

end Deck
end Toth34

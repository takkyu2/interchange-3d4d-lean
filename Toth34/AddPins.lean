module

public import Toth34.Frame

/-! Adding independent failure pins and induction over deterministic pin sets. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers Route Real

namespace Levels

variable (a : Levels)
theorem price {X : Type} [Fintype X] [Nonempty X] (n j : ℕ)
    (h : 2 * count n a.δ ≤ vol X) (hj : (j : ℝ) ≤ a.δ * vol X) :
    (1 / 2 : ℝ) ^ n ≤ (1 - count n a.p / vol X) ^ j := by
  have hv := vol_pos X
  have hp := a.p_pos
  have hk : 0 ≤ count n a.p := div_nonneg (by positivity) hp.le
  have hle : count n a.p ≤ count n a.δ :=
    div_le_div_of_nonneg_left (by positivity) a.pos a.δ_le
  let x := count n a.p / vol X
  have x0 : 0 ≤ x := div_nonneg hk hv.le
  have hx : x ≤ 1/2 := (div_le_iff₀ hv).mpr (by linarith)
  have b : exp (-2 * x) ≤ 1 - x := by
    have eq : -2 * x = -(2*x) := by ring
    rw [eq,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp (2*x)) (show 0 ≤ 1 - x by linarith)]
  have e : (1:ℝ)/2 ≤ exp (-2 * (1024 * a.δ / a.p)) := by
    have g : 1024*a.δ / a.p ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith [a.small])
    linarith [add_one_le_exp (-2 * (1024 * a.δ / a.p))]
  apply (pow_le_pow_left₀ (by norm_num) e n).trans
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le b j)
  rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp]
  have q := mul_le_mul_of_nonneg_right hj x0
  have u : a.δ * vol X * x = n * (1024*a.δ / a.p) := by
    unfold x count
    field_simp
  rw [u] at q
  linarith

end Levels

namespace Deck

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  [Nonempty X] (D : Deck I X) (a : Levels) (sp : Finset X → Prop)

theorem add_cost (M : Law (Finset (I × X))) (E : Finset (I × X))
    (i : I) (T : Finset X) (hs : 2 * Levels.count T.card a.δ ≤ vol X) :
    D.restricted a M E i T * (1 / 2 : ℝ)^T.card ≤
      D.c.miss D.law E (face i T) (M.union (pinLaw X i (Levels.count T.card a.p))) := by
  let K := Levels.count T.card a.p
  have hk : 0 ≤ K := div_nonneg (by positivity) a.p_pos.le
  have hle : K ≤ Levels.count T.card a.δ :=
    div_le_div_of_nonneg_left (by positivity) a.pos a.δ_le
  have h₀ : 0 ≤ K / vol X := div_nonneg hk (vol_pos X).le
  have h₁ : K / vol X ≤ 1 := (div_le_iff₀ (vol_pos X)).mpr (by linarith)
  unfold restricted Wiring.miss Law.prob
  rw [Law.union_E,← M.mul_const]
  apply M.mono
  intro R
  rw [← Law.mul_const,Law.swap]
  apply D.clock.mono
  intro w
  let Z := D.openSet (E ∪ R) w
  by_cases h : D.Good a (E ∪ R) w ∧ face i T ⊆ Z
  case neg =>
    rw [ind_false h,zero_mul]
    exact Law.nonneg_E _ fun _ => (ind_mem _).1
  rw [ind_true h,one_mul,pin_E]
  have hcard : ((slice i Z).card : ℝ) ≤ a.δ * vol X := by
    unfold Z openSet
    rw [D.balance]
    exact h.1
  refine (a.price T.card _ hs hcard).trans ?_
  rw [← choose_void h₀ h₁ (slice i Z)]
  apply Law.prob_mono
  intro U hu x hx
  rw [← union_assoc]
  have hd : x ∈ Z := h.2 hx
  apply mem_dead.mpr
  rintro ⟨n,hn⟩
  rcases mem_union.mp hn with he|he
  · exact mem_dead.mp hd ⟨n,he⟩
  have hh := disjoint_face i U Z |>.mp hu
  exact disjoint_left.mp hh ((dead_iterate _ _ _ _).mpr ((dead_closed _ _ _).mpr hd)) he


omit [Nonempty X] in
theorem down {Y : Type} [Fintype Y] {f : Finset Y → Prop}
    (h : ∀ U, (∀ V, U ⊂ V → f V) → f U) (U : Finset Y) : f U :=
  strongDownwardInductionOn U
    (fun E ih _ => h E fun A ha => ih (card_le_univ A) ha) (card_le_univ U)

omit [Nonempty X] in
theorem bad_more (E : Finset (I × X)) (N : ℝ) (A : Law (Finset (I × X))) :
    ((pinLaw X D.first N).union A).E
      (fun R => D.clock.prob fun w => ¬ D.Good a (E ∪ R) w) ≤ D.q a N := by
  rw [Law.union_E]
  apply Law.mono
  intro R
  rw [← A.const (D.clock.prob fun w => ¬D.Good a R w)]
  apply Law.mono
  intro U
  exact Law.prob_mono _ fun w => mt
    (D.good_mono (subset_union_left.trans subset_union_right))

omit [Nonempty X] in
theorem more (M A : Law (Finset (I × X))) (P : Finset (I × X))
    (ih : ∀ U, D.SparseBound a sp M (P ∪ U)) : D.SparseBound a sp (M.union A) P := by
  intro i T ht
  rw [restricted,Law.union_E,Law.swap]
  rw [← A.const (a.p ^ T.card)]
  apply A.mono
  intro U
  have e (R : Finset (I × X)) : P ∪ (R ∪ U) = P ∪ U ∪ R := by
    rw [union_comm R,union_assoc]
  simp_rw [e]
  exact ih U i T ht

omit [Nonempty X] in
theorem miss_bound (E T : Finset (I × X)) (M : Law (Finset (I × X)))
    (hm : ∃ q, M = marks q) {t : ℝ} (h : D.c.testMean D.law E T M ≤ t) :
    D.c.miss D.law E T M ≤ t ^ T.card := by
  obtain ⟨q,rfl⟩ := hm
  refine (D.c.random_power D.law q E T).trans (pow_le_pow_left₀ ?_ h _)
  exact div_nonneg (sum_nonneg fun _ _ =>
    Law.nonneg_E _ fun _ => (Law.prob_mem _ _).1) (Nat.cast_nonneg _)

theorem bootstrap (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (one : D.OnePoint a sp) (N : ℝ) (hq : D.q a N ≤ a.δ / 8) :
    ∀ E, D.SparseBound a sp (pinLaw X D.first N) E := by
  apply down
  intro E ih i T ht
  by_cases ne : T.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty,pow_zero]
    exact (Law.mono _ (g := fun _ => 1) (fun _ => (Law.prob_mem _ _).2)).trans_eq
      (Law.const _ _)
  by_cases he : face i T ⊆ E
  · refine le_trans ?_ (pow_nonneg a.p_pos.le T.card)
    rw [← (pinLaw X D.first N).const 0]
    apply Law.mono
    intro R
    rw [Law.prob,← D.clock.const 0]
    apply Law.mono
    intro w
    apply le_of_eq
    apply ind_false
    rintro ⟨_,hz⟩
    obtain ⟨x,hx⟩ := ne
    have hx' : (i,x) ∈ face i T := (in_face _ _ _ _).mpr ⟨rfl,hx⟩
    exact mem_dead.mp (hz hx') (pin_live _ (mem_union_left _ (he hx')))
  let K := Levels.count T.card a.p
  let M := (pinLaw X D.first N).union (pinLaw X i K)
  have hr : D.c.testMean D.law E (face i T) M ≤ a.p/2 := by
    apply one E i T _ _ ht ne a.δ_le le_rfl
    · exact (D.bad_more a _ _ _).trans hq
    intro U
    apply D.more a sp
    intro V
    apply ih
    refine ⟨((subset_union_left.trans subset_union_left).trans subset_union_left),?_⟩
    exact fun h => he (((subset_union_right.trans subset_union_left).trans
      subset_union_left).trans h)
  have hm : ∃ r, M = marks r := by
    unfold M
    rw [pin_marks,pin_marks,union_marks]
    exact ⟨_,rfl⟩
  have h := (D.add_cost a (pinLaw X D.first N) E i T (size T ht)).trans
    (D.miss_bound _ _ M hm hr)
  rw [card_face,show a.p / 2 = a.p * (1 / 2) by ring,mul_pow] at h
  exact le_of_mul_le_mul_right h (pow_pos (by norm_num : (0:ℝ) < 1 / 2) _)

end Deck
end Toth34

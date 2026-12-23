module

public import Toth34.Oscillation

/-! Concentration and pair probabilities for independent failure pins. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

open Readers

variable {X : Type} [DecidableEq X] [Fintype X] [Nonempty X] {K p : ℝ}

theorem mark_mean (hn : 0 ≤ K) (hv : K ≤ vol X) :
    (chooseSet X (K/vol X)).E (fun F => (F.card:ℝ)) = K := by
  have a := div_nonneg hn (vol_pos X).le
  have b := (div_le_one (vol_pos X)).mpr hv
  simp_rw [← sum_ind]
  rw [Law.sum _ univ (fun x F => ind (x ∈ F))]
  change ∑ x, (chooseSet X (K/vol X)).prob (fun F => x ∈ F) = _
  simp_rw [choose_mem a b]
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact mul_div_cancel₀ _ (vol_pos X).ne'

theorem mark_second (hn : 0 ≤ K) (hv : K ≤ vol X) :
    (chooseSet X (K/vol X)).E (fun F => (F.card:ℝ)^2) ≤ K * (K+1) := by
  let P := chooseSet X (K/vol X)
  have a := div_nonneg hn (vol_pos X).le
  have b := (div_le_one (vol_pos X)).mpr hv
  have e (F : Finset X) : (F.card:ℝ)^2 = ∑ x, ind (x ∈ F) * F.card := by
    rw [← sum_mul,sum_ind,pow_two]
  have step (x : X) : P.E (fun F => ind (x ∈ F) * F.card) ≤ (K/vol X) * (K+1) := by
    unfold P
    rw [choose_force a b x (fun F => (F.card:ℝ))]
    apply mul_le_mul_of_nonneg_left _ a
    have h : P.E (fun F => ((insert x F).card:ℝ)) ≤ P.E (fun F => (F.card:ℝ)+1) :=
      P.mono fun F => by exact_mod_cast card_insert_le x F
    rw [P.add,P.const] at h
    exact h.trans_eq (by rw [show P.E (fun F => (F.card:ℝ)) = K from mark_mean hn hv])
  simp_rw [e]
  rw [P.sum univ (fun x F => ind (x ∈ F) * (F.card:ℝ))]
  refine (sum_le_sum fun x _ => step x).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,← mul_assoc]
  change vol X * (K/vol X) * _ = _
  rw [mul_div_cancel₀ _ (vol_pos X).ne']

theorem mark_variance (hn : 0 ≤ K) (hv : K ≤ vol X) :
    (chooseSet X (K/vol X)).E (fun F => ((F.card:ℝ)-K)^2) ≤ K := by
  simp_rw [sub_sq]
  rw [Law.add,Law.sub,Law.const,Law.mul_const,Law.const_mul,mark_mean hn hv]
  linarith only [mark_second hn hv]

theorem mark_size (hn : 0 < K) (hv : K ≤ vol X) :
    (chooseSet X (K/vol X)).prob (fun F => ¬(K/2 ≤ F.card ∧ (F.card:ℝ) ≤ 2*K)) ≤
      4/K := by
  have h (x : ℝ) : ind (¬(K/2 ≤ x ∧ x ≤ 2*K)) * K^2 ≤ 4 * (x-K)^2 := by
    by_cases a : K/2 ≤ x ∧ x ≤ 2*K
    · rw [ind_false (not_not.mpr a),zero_mul]; positivity
    rw [ind_true a,one_mul]
    rcases not_and_or.mp a with b|b
    · nlinarith [sq_nonneg (2*x-K)]
    nlinarith [sq_nonneg (x-2*K)]
  apply le_of_mul_le_mul_right _ (show 0 < K^2 by positivity)
  rw [Law.prob,← Law.mul_const]
  refine (Law.mono _ (fun F : Finset X => h F.card)).trans ?_
  rw [Law.const_mul]
  exact (mul_le_mul_of_nonneg_left (mark_variance hn.le hv) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by field_simp)

omit [Nonempty X] in
theorem mark_pair (a : 0 ≤ p) (b : p ≤ 1) (x y : X) :
    (chooseSet X p).prob (fun F => x ≠ y ∧ x ∈ F ∧ y ∈ F) ≤ p^2 := by
  by_cases h : x = y
  · subst y; simp [Law.prob,sq_nonneg]
  simp only [h,ne_eq,not_false_eq_true,true_and,Law.prob,ind_and]
  rw [choose_force a b x (fun F => ind (y ∈ F))]
  simp_rw [mem_insert,or_iff_right (Ne.symm h)]
  change p * (chooseSet X p).prob _ ≤ _
  rw [choose_mem a b,pow_two]

omit [Nonempty X] in
theorem mark_hit (a : 0 ≤ p) (b : p ≤ 1) (T : Finset X) :
    (chooseSet X p).prob (fun F => ¬Disjoint F T) ≤ T.card * p := by
  refine le_trans ((chooseSet X p).prob_le_sum T (fun x F => x ∈ F) ?_) ?_
  · intro F h
    obtain ⟨x,hx,ht⟩ := not_disjoint_iff.mp h
    exact ⟨x,ht,hx⟩
  simp [choose_mem a b]

end Toth34.Grid

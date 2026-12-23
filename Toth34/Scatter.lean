module

public import Toth34.MarkCount
public import Toth34.Charge

/-! Sufficient separation for sparse tests and the probability of collisions. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

open Readers

variable {d N : ℕ} {X : Type} [DecidableEq X] [Fintype X] {G : Ground X} {B b k r m : ℕ}

def separated (G : Ground X) (r : ℕ) (A : Finset X) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r < G.dist x y

namespace Chart
variable (C : Chart d N G)

include C in
theorem sparse_of_separated (hp : 0 < B) (hb : 0 < b) {A : Finset X}
    (h : separated G (2*B^k) A) (ha : A.card ≤ 6*b^k) : Sparse G B b A := by
  intro x j
  rcases le_total k j with e|e
  · exact (card_le_card inter_subset_left).trans
      (ha.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right hb e)))
  have h1 : (A ∩ ball G x (B^j)).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hy,fy⟩ := mem_inter.mp hy
    obtain ⟨hz,fz⟩ := mem_inter.mp hz
    by_contra ne
    have := C.across (mem_ball.mp fy) (mem_ball.mp fz)
    have := h y hy z hz ne
    have := Nat.pow_le_pow_right hp e
    omega
  exact h1.trans (show 0 < 6*b^j by positivity)

include C in
theorem mark_near {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1) (x : X) (r : ℕ) :
    (chooseSet X p).prob (fun F => x ∈ F ∧ ∃ y ∈ F, x ≠ y ∧ G.dist x y ≤ r) ≤
      ((2*r+1:ℕ):ℝ)^d * p^2 := by
  refine le_trans ((chooseSet X p).prob_le_sum (ball G x r)
    (fun y F => x ≠ y ∧ x ∈ F ∧ y ∈ F) ?_) ?_
  · rintro F ⟨hx,y,hy,ne,he⟩
    exact ⟨y,mem_ball.mpr he,ne,hx,hy⟩
  refine (sum_le_sum fun y _ => mark_pair a b x y).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast C.ball_card x r) (sq_nonneg _)

include C in
theorem mark_separation {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1) (r : ℕ) :
    (chooseSet X p).prob (fun F => ¬ separated G r F) ≤
      vol X * (((2*r+1:ℕ):ℝ)^d * p^2) := by
  refine le_trans ((chooseSet X p).prob_le_sum univ
    (fun x F => x ∈ F ∧ ∃ y ∈ F, x ≠ y ∧ G.dist x y ≤ r) ?_) ?_
  · intro F he
    unfold separated at he
    push Not at he
    obtain ⟨x,hx,y,hy,ne,hh⟩ := he
    exact ⟨x,mem_univ _,hx,y,hy,ne,hh⟩
  refine (sum_le_sum fun x _ => C.mark_near a b x r).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,vol]

variable [Nonempty X]

omit [DecidableEq X] in
include C in
theorem sample_near (i j : Fin m) (r : ℕ) :
    (samples X m).prob (fun w => i ≠ j ∧ G.dist (w i) (w j) ≤ r) ≤
      ((2*r+1:ℕ):ℝ)^d / vol X := by
  rw [samples,Law.prob,← joint_refresh _ j]
  refine le_trans ?_ ((samples X m).const _).le
  apply Law.mono
  intro w
  by_cases e : i = j
  · simp [e,refresh]; exact div_nonneg (by positivity) (vol_pos _).le
  simp only [refresh,update_self,update_of_ne e,ne_eq,e,not_false_eq_true,true_and]
  rw [uniform_E,hits_sum]
  apply div_le_div_of_nonneg_right _ (vol_pos X).le
  exact_mod_cast C.ball_card (w i) r

omit [Nonempty X] in
include C in
theorem eligible (hp : 0 < B) (a : Levels) (hm : a.m ≤ 6*2^k) (w : Fin a.m → X)
    (h : ∀ i j, i ≠ j → 2*B^k < G.dist (w i) (w j)) :
    Eligible a (Sparse G B 2) (sampleSet w) := by
  have wi : Injective w := by
    intro i j e
    by_contra ne
    have g := h i j ne
    rw [e,G.self] at g
    omega
  have c : (sampleSet w).card = a.m := by
    rw [sampleSet,card_image_of_injective _ wi,card_univ,Fintype.card_fin]
  refine ⟨C.sparse_of_separated hp (by decide) (k := k) ?_ (c.le.trans hm),c⟩
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact h i j (fun e => ne (congrArg w e))

include C in
theorem sample_fail (hp : 0 < B) (a : Levels) (hm : a.m ≤ 6*2^k) :
    (samples X a.m).prob (fun w => ¬Eligible a (Sparse G B 2) (sampleSet w)) ≤
      a.m ^ 2 * (((2*(2*B^k)+1:ℕ):ℝ)^d / vol X) := by
  refine le_trans ((samples X a.m).prob_le_sum (univ : Finset (Fin a.m × Fin a.m))
    (fun i w => i.1 ≠ i.2 ∧ G.dist (w i.1) (w i.2) ≤ 2*B^k) ?_) ?_
  · intro w he
    have g := mt (C.eligible hp a hm w) he
    push Not at g
    obtain ⟨i,j,ne,h⟩ := g
    exact ⟨(i,j),mem_univ _,ne,h⟩
  refine (sum_le_sum fun i _ => C.sample_near i.1 i.2 _).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_two]

def pairFactor (X : Type) [Fintype X] (d B k : ℕ) : ℝ :=
  ((2*(2*B^k)+1:ℕ):ℝ)^d / vol X

include C in
theorem fail_size (hp : 0 < B) (T : Finset X) {K : ℝ} (hk : 0 < K)
    (hv : K ≤ vol X) (hT : T.card ≤ K) (hw : 2*K ≤ 6*8^k) :
    (chooseSet X (K/vol X)).prob
      (fun F => ¬(K/2 ≤ F.card ∧ Disjoint F T ∧ Sparse G B 8 F)) ≤
      4/K + 2 * (K^2 * pairFactor X d B k) := by
  let p := K/vol X
  have h := vol_pos X
  have a : 0 ≤ p := (div_pos hk h).le
  have b : p ≤ 1 := (div_le_one h).mpr hv
  let P := chooseSet X p
  let A (F : Finset X) := K/2 ≤ F.card ∧ (F.card:ℝ) ≤ 2*K
  have t : P.prob (fun F => ¬(K/2 ≤ F.card ∧ Disjoint F T ∧ Sparse G B 8 F)) ≤
      P.prob (fun F => ¬A F) + (P.prob (fun F => ¬Disjoint F T) +
        P.prob (fun F => ¬separated G (2*B^k) F)) := by
    unfold Law.prob
    rw [← P.add,← P.add]
    apply P.mono
    intro F
    refine (ind_mono (B := ¬ A F ∨ ¬Disjoint F T ∨ ¬separated G (2*B^k) F) ?_).trans
      ((ind_or _ _).trans (add_le_add le_rfl (ind_or _ _)))
    intro neg
    by_contra! bad
    exact neg ⟨bad.1.1,bad.2.1,C.sparse_of_separated hp (by decide) bad.2.2
      (by exact_mod_cast bad.1.2.trans hw)⟩
  refine t.trans (add_le_add (mark_size hk hv) ?_)
  let D : ℝ := ((2*(2*B^k)+1:ℕ):ℝ)^d
  have hD : 1 ≤ D := by
    exact one_le_pow₀ (show (1:ℝ) ≤ ((2*(2*B^k)+1:ℕ):ℝ) by exact_mod_cast Nat.le_add_left _ _)
  rw [two_mul (K^2 * pairFactor X d B k)]
  refine add_le_add ((mark_hit a b T).trans ?_) ((C.mark_separation a b _).trans_eq ?_)
  · refine (mul_le_mul_of_nonneg_right hT a).trans ?_
    change K * (K/vol X) ≤ K^2 * (D/vol X)
    rw [← mul_div_assoc,← mul_div_assoc,← pow_two]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hD) h.le
  change vol X * (D * (K/vol X)^2) = K^2 * (D/vol X)
  field_simp

end Chart
end Toth34.Grid

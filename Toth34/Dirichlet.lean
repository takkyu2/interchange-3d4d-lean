module

public import Toth34.Heat

/-! A discrete Dirichlet estimate for a complete ordered sweep of the free bonds. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

variable {I X : Type} [DecidableEq X] [Fintype X]

namespace Bond
def cost (e : Bond X) (O : Finset X) (f : X → ℝ) :=
  if e.x ∉ O ∧ e.y ∉ O then (f e.x - f e.y)^2 else 0

omit [Fintype X] in
theorem cost_nonneg (e : Bond X) (O : Finset X) (f : X → ℝ) : 0 ≤ e.cost O f := by
  unfold cost; split <;> positivity

theorem change_le (e : Bond X) (t q : ℝ) (ht : 0 ≤ t) (hq : t ≤ q)
    (hs : q ≤ 1/2) (f : X → ℝ) (x : X) :
    (e.mix t f x - f x)^2 ≤ q * (sq f - sq (e.mix t f)) := by
  have p : t^2 ≤ q * (2*t*(1-t)) := by
    calc
      _ ≤ q*t := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hq ht
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (ht.trans hq)
  rw [e.loss,← mul_assoc]
  have r := mul_le_mul_of_nonneg_right p (sq_nonneg (f e.x - f e.y))
  by_cases h : e.Touch x
  · rcases h with rfl|rfl
    · rw [e.mix_x]
      exact le_trans (le_of_eq (by ring)) r
    rw [e.mix_y]
    exact le_trans (le_of_eq (by ring)) r
  rw [e.away h,sub_self,zero_pow (by decide : 2 ≠ 0)]
  exact le_trans (by positivity) r

theorem cost_compare (e : Bond X) (O : Finset X) (q t : ℝ) (hq : 0 ≤ q)
    (hs : q ≤ 1/2) (ht : t = if e.x ∉ O ∧ e.y ∉ O then q else 0)
    (f g : X → ℝ) (h : ∀ x, (g x - f x)^2 ≤ sq f - sq g) :
    q * e.cost O f ≤ 2 * (sq g - sq (e.mix t g)) + 8 * q * (sq f - sq g) := by
  rw [e.loss,ht,cost]
  split
  · have h₁ : (f e.x - f e.y)^2 ≤ 2*(g e.x - g e.y)^2 + 8*(sq f - sq g) := by
      nlinarith [h e.x,h e.y,
        sq_nonneg (f e.x - f e.y - 2 * (g e.x - g e.y)),
        sq_nonneg (g e.x - f e.x + (g e.y - f e.y))]
    have h₂ : q ≤ 2*q*(1-q) := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h₁ hq,
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg (g e.x - g e.y))]
  simp only [mul_zero,zero_mul,zero_add]
  exact mul_nonneg (by positivity) ((sq_nonneg _).trans (h e.x))

end Bond

private theorem next_variation {k a b v w q : ℝ} (hk : 0 ≤ k) (h0 : 0 ≤ q*v)
    (ha : a^2 ≤ k*q*v) (hb : b^2 ≤ q*w) :
    (a+b)^2 ≤ (k+1)*q*(v+w) := by
  rcases hk.eq_or_lt with eq|h
  · rw [← eq] at ha ⊢
    have az : a = 0 := by nlinarith
    rw [az,zero_add,zero_add,one_mul]
    exact hb.trans (by nlinarith)
  apply le_of_mul_le_mul_left _ h
  nlinarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ k+1 by linarith),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ k*(k+1) by positivity),sq_nonneg (a-k*b)]

namespace Heat

variable (H : Heat I X)

theorem variation (l : List I) (f : X → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (hs : q ≤ 1/2) (h : ∀ i ∈ l, H.t i ≤ q) (x : X) :
    (H.run l f x - f x)^2 ≤ l.length*q*(sq f - sq (H.run l f)) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l i ih =>
    have a := ih (fun j hj => h j (by simp [hj]))
    have b := (H.edge i).change_le _ _ (H.valid i).1 (h i (by simp)) hs (H.run l f) x
    change (H.step i _ _ - _)^2 ≤ q * (_ - sq (H.step i _)) at b
    have z := next_variation (Nat.cast_nonneg _)
      (mul_nonneg hq (sub_nonneg.mpr (H.contraction l f))) a b
    rw [sub_add_sub_cancel'] at z
    rw [sub_add_sub_cancel] at z
    simpa only [snoc,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] using z

theorem sum_cost (l : List I) (f : X → ℝ) (O : Finset X) (q : ℝ)
    (hq : 0 ≤ q) (hs : q ≤ 1/2) (hl : l.length * q ≤ 1)
    (h : ∀ i ∈ l, H.t i = if (H.edge i).x ∉ O ∧ (H.edge i).y ∉ O then q else 0) :
    q * (l.map fun i => (H.edge i).cost O f).sum ≤
      (2 + 8*(l.length*q)) * (sq f - sq (H.run l f)) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l i ih =>
    simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] at hl ⊢
    have hl' : l.length * q ≤ 1 := by linarith
    have h' := fun j (hj : j ∈ l) => h j (by simp [hj])
    have e := ih hl' h'
    have hyp (j : I) (hj : j ∈ l) : H.t j ≤ q := by rw [h' j hj]; split <;> first | exact le_rfl | exact hq
    have hh (x : X) : (H.run l f x - f x)^2 ≤ sq f - sq (H.run l f) :=
      (H.variation _ f _ hq hs hyp x).trans (mul_le_of_le_one_left
        (sub_nonneg.mpr (H.contraction _ _)) hl')
    have d := (H.edge i).cost_compare O q _ hq hs (h i (by simp)) f _ hh
    have c := (H.edge i).contraction (H.valid i).1 (H.valid i).2 (H.run l f)
    simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,snoc,step]
    linarith only [d,e,mul_le_mul_of_nonneg_left c (show 0 ≤ (l.length+1:ℝ)*q by positivity)]

end Heat
end Toth34

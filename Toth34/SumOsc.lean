module

public import Toth34.Anchor

/-! A uniform bound for the squared deviations on any wide test set. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

variable {d N : ℕ} {X : Type} [DecidableEq X] [Fintype X] {G : Ground X} {B J n : ℕ}

theorem weighted_sq (J : ℕ) (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) :
    (∑ j ∈ range (J+1), (1/16:ℝ)^j * Real.sqrt (p j))^2 ≤
      2 * ∑ j ∈ range (J+1), (1/16:ℝ)^j * p j := by
  have q (j : ℕ) : ((1/4:ℝ)^j)^2 = (1/16:ℝ)^j := by
    rw [← pow_mul,mul_comm j,pow_mul]; norm_num
  have t := sum_mul_sq_le_sq_mul_sq (range (J+1)) (fun j => (1/4:ℝ)^j)
    (fun j => (1/4:ℝ)^j * Real.sqrt (p j))
  simp only [← mul_assoc,← pow_two,mul_pow,q,Real.sq_sqrt (hp _)] at t
  refine t.trans (mul_le_mul_of_nonneg_right (geometric_le (by norm_num) (by norm_num) _) ?_)
  exact sum_nonneg fun j _ => mul_nonneg (by positivity) (hp j)

theorem patch_radius (hb : 100000 ≤ B) (n j : ℕ) :
    B^n + 30000*B*B^j ≤ B^(n+2+j) := by
  have hp : 0 < B := by omega
  have a := Nat.le_mul_of_pos_right (B^n) (pow_pos hp j)
  have c := Nat.le_mul_of_pos_left (B^j) (pow_pos hp n)
  calc
    _ ≤ B^n * B^j + 30000*B*(B^n * B^j) := Nat.add_le_add a (Nat.mul_le_mul_left _ c)
    _ = (1+30000*B) * (B^n * B^j) := by ring
    _ ≤ B^2 * (B^n * B^j) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

def budget (B n : ℕ) : ℝ := (pathFactor B)^2 * 4 * (6*8^(n+2))

theorem budget_pos (h : 0 < B) (n : ℕ) : 0 < budget B n := by
  unfold budget pathFactor; positivity

omit [Fintype X] in
theorem osc_sq (G : Ground X) (B J R : ℕ) (O : Finset X) (f : X → ℝ) (x : X) :
    osc G B J R O f x ^ 2 ≤ (pathFactor B)^2 *
      (2 * ∑ j ∈ range (J+1), (1/16:ℝ)^j * patch G B R O f x j) := by
  simp only [osc,fluct,← mul_sum,mul_pow]
  exact mul_le_mul_of_nonneg_left
    (weighted_sq _ _ (fun _ => charge_nonneg _ _ _ _ _)) (sq_nonneg _)

namespace Chart
variable (C : Chart d N G)

include C in
theorem patch_sum (hb : 100000 ≤ B) (O : Finset X) (f : X → ℝ)
    {T : Finset X} (ht : Sparse G B 8 T) (n j : ℕ) :
    ∑ x ∈ T, (1/16:ℝ)^j * patch G B (B^n) O f x j ≤
      (1/2:ℝ)^j * (6*8^(n+2) * G.energy O f) := by
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (C.charge_sparse O f ht (patch_radius hb n j))
    (by positivity : 0 ≤ (1/16:ℝ)^j)).trans_eq ?_
  rw [Nat.cast_ofNat,pow_add (8:ℝ) (n+2) j,show (1/2:ℝ) = (1/16)*8 by norm_num,mul_pow]
  ring

include C in
theorem osc_sum (hb : 100000 ≤ B) (O : Finset X) (f : X → ℝ)
    {T : Finset X} (ht : Sparse G B 8 T) (J n : ℕ) :
    ∑ x ∈ T, osc G B J (B^n) O f x ^ 2 ≤ budget B n * G.energy O f := by
  refine (sum_le_sum (fun x _ => osc_sq G B J (B^n) O f x)).trans ?_
  rw [← mul_sum,← mul_sum,sum_comm]
  have t := sum_le_sum (s := range (J+1)) (fun j _ => C.patch_sum hb O f ht n j)
  rw [← sum_mul] at t
  have e := G.nonneg O f
  have a := t.trans (mul_le_mul_of_nonneg_right
    (geometric_le (by norm_num) le_rfl _) (by positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a
    (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg (pathFactor B))).trans_eq ?_
  unfold budget; ring

def spatial (h : RangeOK B N J) (bl : Ample B) (hd : 3 ≤ d) (hu : d ≤ 4)
    (s : Horizon) (hr : s.R = B^n) (hs : s.R ≤ N) (hb : budget B n ≤ s.β) :
    Spatial G s where
  tests := Sparse G B 2
  wide := Sparse G B 8
  incl := fun _ a => a.widen (by decide)
  bad := C.irregular B J s.R
  regular := by
    intro O f hf
    refine ⟨C.value B O f J 0,osc G B J s.R O f,C.value_unit B O f hf J 0,
      osc_nonneg G B J s.R O f,?_,?_⟩
    · intro x y fy e hx
      exact C.terminal f h bl hd hu hs hx y fy e
    intro T ht
    rw [hr]
    exact (C.osc_sum h.base O f ht J n).trans (mul_le_mul_of_nonneg_right hb (G.nonneg _ _))

end Chart
end Toth34.Grid

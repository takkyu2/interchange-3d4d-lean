module

public import Toth34.Observe

/-! Counting-measure scalar products and a single two-site averaging step. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

variable {X : Type} [DecidableEq X] [Fintype X]

def dot (f g : X → ℝ) : ℝ := ∑ x, f x * g x
def sq (f : X → ℝ) : ℝ := dot f f
def UnitVal (f : X → ℝ) : Prop := ∀ x, 0 ≤ f x ∧ f x ≤ 1

omit [DecidableEq X] in
theorem dot_comm (f g : X → ℝ) : dot f g = dot g f :=
  sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq X] in
theorem dot_le_sq (f g : X → ℝ) : 2 * dot f g ≤ sq f + sq g := by
  unfold sq dot
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  nlinarith [sq_nonneg (f i - g i)]

omit [DecidableEq X] in
theorem dot_mono {f g h : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (e : ∀ x, g x ≤ h x) : dot f g ≤ dot f h :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (e _) (hf _)

omit [DecidableEq X] in
theorem dot_add (f g h : X → ℝ) :
    dot (fun x => f x + g x) h = dot f h + dot g h := by simp [dot,add_mul,sum_add_distrib]

omit [DecidableEq X] in
theorem dot_sub (f g h : X → ℝ) :
    dot (fun x => f x - g x) h = dot f h - dot g h := by simp [dot,sub_mul,sum_sub_distrib]

omit [DecidableEq X] in
theorem dot_scale (a : ℝ) (f g : X → ℝ) :
    dot (fun x => a * f x) g = a * dot f g := by simp [dot,mul_sum,mul_assoc]

omit [DecidableEq X] in
theorem sq_shift (f g : X → ℝ) (a : ℝ) :
    sq (fun x => f x + a * g x) = sq f + 2*a*dot g f + a^2*sq g := by
  unfold sq dot
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

structure Bond (X : Type) where
  x : X
  y : X
  ne : x ≠ y

namespace Bond

variable (e : Bond X)

def Touch (x : X) : Prop := x = e.x ∨ x = e.y

def mix (t : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  (1 - t)*f x + t*f (Equiv.swap e.x e.y x)

omit [Fintype X] in
@[simp] theorem mix_x (t : ℝ) (f : X → ℝ) : e.mix t f e.x = (1-t)*f e.x + t*f e.y :=
  by simp [mix]

omit [Fintype X] in
@[simp] theorem mix_y (t : ℝ) (f : X → ℝ) : e.mix t f e.y = (1-t)*f e.y + t*f e.x :=
  by simp [mix]

omit [Fintype X] in
theorem away {z : X} (hz : ¬e.Touch z) (t : ℝ) (f : X → ℝ) : e.mix t f z = f z := by
  rw [mix,Equiv.swap_apply_of_ne_of_ne (not_or.mp hz).1 (not_or.mp hz).2]
  ring

omit [Fintype X] in
theorem mix_mono {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {f g : X → ℝ} (h : ∀ x, f x ≤ g x) (z : X) : e.mix t f z ≤ e.mix t g z :=
  add_le_add (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (h _) ht)

omit [Fintype X] in
@[simp] theorem mix_const (t a : ℝ) : e.mix t (fun _ => a) = fun _ => a := by
  funext x
  unfold mix
  ring

omit [Fintype X] in
theorem mix_unit {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {f : X → ℝ} (hf : UnitVal f) :
    UnitVal (e.mix t f) := by
  intro x
  have h := e.mix_mono ht ht' (f := fun _ => 0) (fun z => (hf z).1) x
  have g := e.mix_mono ht ht' (g := fun _ => 1) (fun z => (hf z).2) x
  rw [mix_const] at h g
  exact ⟨h,g⟩

theorem sum_two (f : X → ℝ) (h : ∀ z, ¬ e.Touch z → f z = 0) :
    ∑ z, f z = f e.x + f e.y := by
  rw [← sum_subset (subset_univ ({e.x,e.y} : Finset X)) (by
    intro z _ hz
    exact h z (by simpa [Touch] using hz))]
  simp [e.ne]

theorem adjoint (t : ℝ) (f g : X → ℝ) : dot (e.mix t f) g = dot f (e.mix t g) := by
  apply sub_eq_zero.mp
  rw [dot,dot,← sum_sub_distrib,e.sum_two]
  · simp only [mix_x,mix_y]
    ring
  intro z hz
  rw [e.away hz,e.away hz,sub_self]

theorem loss (t : ℝ) (f : X → ℝ) :
    sq f - sq (e.mix t f) = 2*t*(1-t)*(f e.x-f e.y)^2 := by
  rw [sq,sq,dot,dot,← sum_sub_distrib,e.sum_two]
  · simp only [mix_x,mix_y]
    ring
  intro z hz
  rw [e.away hz,sub_self]

theorem contraction {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (f : X → ℝ) :
    sq (e.mix t f) ≤ sq f := by
  rw [← sub_nonneg,e.loss]
  exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht')) (sq_nonneg _)

end Bond
end Toth34

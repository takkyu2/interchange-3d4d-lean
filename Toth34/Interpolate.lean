module

public import Toth34.Signal

/-! Interpolation of boundary data. Only the endpoints require zeros on the failure pins. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

variable {X I : Type} [DecidableEq X] {G : Ground X} {s : Horizon} {D : Spatial G s}
  {T F : Finset X} {K : ℝ}

def data (T F : Finset X) (f : X → ℝ) (t : ℝ) (x : X) :=
  f x + (t - 1) * signal T F x

omit [DecidableEq X] in
theorem data_one (T F : Finset X) (f : X → ℝ) : data T F f 1 = f := by
  ext; simp [data]

omit [DecidableEq X] in
theorem mark_sum [Fintype X] (T : Finset X) : ∑ x, mark T x = T.card := sum_ind T

namespace Placement
variable (h : Placement D T F K)
include h

theorem clamps {f : X → ℝ} (hf : UnitVal f) (ht : ∀ x ∈ T, f x = 1)
    (he : ∀ x ∈ F, f x = 0) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    UnitVal (data T F f t) := by
  intro x
  by_cases hx : x ∈ T
  · have hy := disjoint_right.mp h.failure.2.1 hx
    have a : data T F f t x = t := by simp [data,signal,mark,hx,hy,ht x hx]
    rw [a]
    exact ⟨h₀,h₁⟩
  by_cases hy : x ∈ F
  · have a : data T F f t x = (1 - t) * (T.card / (F.card:ℝ)) := by
      simp [data,signal,mark,hx,hy,he x hy]; ring
    rw [a]
    have b := div_nonneg h.tpos.le h.fpos.le
    exact ⟨mul_nonneg (by linarith) b,(mul_le_of_le_one_left b (by linarith)).trans h.ratio⟩
  simpa [data,signal,mark,hx,hy] using hf x

variable [Fintype X]

theorem initial {f : X → ℝ} (ht : ∀ x ∈ T, f x = 1) (he : ∀ x ∈ F, f x = 0) :
    sq (data T F f 0) ≤ sq f - T.card + 2*T.card/K*T.card := by
  let b := T.card / (F.card:ℝ)
  have e (x : X) : data T F f 0 x * data T F f 0 x =
      f x * f x - mark T x + b^2 * mark F x := by
    by_cases hx : x ∈ T
    · have hy := disjoint_right.mp h.failure.2.1 hx
      simp [data,signal,mark,hx,hy,ht x hx]
    by_cases hy : x ∈ F
    · simp [data,signal,mark,hx,hy,he x hy,b]; ring
    simp [data,signal,mark,hx,hy]
  unfold sq dot
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,mark_sum,mark_sum]
  have be : b * F.card = T.card := div_mul_cancel₀ _ h.fpos.ne'
  rw [pow_two,mul_assoc b b _,be]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h.twice h.tpos.le)

theorem coarse (H : Heat I X) (l : List I) {g : X → ℝ} (hg : UnitVal g) :
    dot (H.run l (signal T F)) g ≤ T.card := by
  have d (A : Finset X) :
      0 ≤ dot (H.run l (mark A)) g ∧ dot (H.run l (mark A)) g ≤ A.card := by
    rw [H.adjoint,dot_mark]
    have h := H.unit l.reverse hg
    refine ⟨sum_nonneg fun _ _ => (h _).1,?_⟩
    simpa using sum_le_card_nsmul A _ 1 (fun x _ => (h x).2)
  unfold signal
  rw [H.shift,dot_add,dot_scale,neg_div,neg_mul,← sub_eq_add_neg]
  exact (sub_le_self _ (mul_nonneg (div_nonneg h.tpos.le h.fpos.le) (d F).1)).trans (d T).2

end Placement

variable [Fintype X]

theorem data_increment (H : Heat I X) (l : List I) (T F : Finset X) (f : X → ℝ)
    (t d : ℝ) :
    sq (H.run l (data T F f (t+d))) ≤ sq (H.run l (data T F f t)) +
      d * (2 * dot (H.run l (signal T F)) (H.run l (data T F f (t+d)))) := by
  have e : H.run l (data T F f t) =
      (fun x => H.run l (data T F f (t+d)) x + (-d)*H.run l (signal T F) x) := by
    rw [← H.shift]
    congr 1
    ext; unfold data; ring
  have pos : 0 ≤ sq (H.run l (signal T F)) :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  rw [e,sq_shift]
  linarith only [mul_nonneg (sq_nonneg d) pos]

end Toth34

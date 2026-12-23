module

public import Toth34.PinTest

/-! Finite conditional expectations, including events of probability zero. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers

@[simp] theorem ind_true {A : Prop} (h : A) : ind A = 1 := ite_eq_left h
@[simp] theorem ind_false {A : Prop} (h : ¬A) : ind A = 0 := ite_eq_right h

theorem ind_and (A B : Prop) : ind (A ∧ B) = ind A * ind B := by
  by_cases a : A <;> simp [a]

theorem ind_or (A B : Prop) : ind (A ∨ B) ≤ ind A + ind B := by
  by_cases a : A <;> by_cases b : B <;> simp [a,b]

namespace Readers.Law

variable {Ω Ψ : Type*} [Fintype Ω] (p : Law Ω)

theorem mono_on {f g : Ω → ℝ} (h : ∀ x, 0 < p.mass x → f x ≤ g x) : p.E f ≤ p.E g := by
  apply sum_le_sum
  intro x _
  rcases (p.nonneg x).eq_or_lt with he|ht
  · rw [← he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h x ht) ht.le

theorem congr_on {f g : Ω → ℝ} (h : ∀ x, 0 < p.mass x → f x = g x) : p.E f = p.E g :=
  le_antisymm (p.mono_on fun x hx => (h x hx).le) (p.mono_on fun x hx => (h x hx).ge)

theorem prob_mono {A B : Ω → Prop} (h : ∀ w, A w → B w) : p.prob A ≤ p.prob B :=
  p.mono fun w => ind_mono (h w)

theorem prob_le_sum {ι : Type*} (s : Finset ι) (B : ι → Ω → Prop) {A : Ω → Prop}
    (h : ∀ w, A w → ∃ i ∈ s, B i w) :
    p.prob A ≤ ∑ i ∈ s, p.prob (B i) := by
  unfold prob
  rw [← p.sum s (fun i w => ind (B i w))]
  apply p.mono
  intro w
  have t : ∀ i ∈ s, 0 ≤ ind (B i w) := fun _ _ => (ind_mem _).1
  by_cases hw : A w
  · obtain ⟨i,hi,hb⟩ := h w hw
    exact (ind_mono (fun _ => hb)).trans (single_le_sum t hi)
  rw [ind_false hw]
  exact sum_nonneg t

theorem swap [Fintype Ψ] (q : Law Ψ) (f : Ω → Ψ → ℝ) :
    p.E (fun x => q.E (f x)) = q.E fun y => p.E (fun x => f x y) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

variable (F : Ω → Ψ)

def cond (x : Ω) (f : Ω → ℝ) : ℝ :=
  p.E (fun w => ind (F w = F x) * f w) / p.prob (fun w => F w = F x)

theorem cell_pos {x : Ω} (hx : 0 < p.mass x) :
    0 < p.prob (fun w => F w = F x) := by
  exact sum_pos' (fun w _ => mul_nonneg (p.nonneg w) (ind_mem _).1)
    ⟨x,mem_univ x,by simpa using hx⟩

theorem cond_const {x : Ω} (hx : 0 < p.mass x) (a : ℝ) : p.cond F x (fun _ => a) = a := by
  rw [cond,p.mul_const,div_eq_iff (p.cell_pos F hx).ne',mul_comm]
  rfl

theorem cond_mono (x : Ω) {f g : Ω → ℝ} (h : ∀ w, F w = F x → f w ≤ g w) :
    p.cond F x f ≤ p.cond F x g := by
  apply div_le_div_of_nonneg_right _ (p.prob_mem _).1
  apply p.mono
  intro w
  by_cases he : F w = F x
  · simpa [he] using h w he
  simp [he]

theorem cond_congr (x : Ω) {f g : Ω → ℝ} (h : ∀ w, F w = F x → f w = g w) :
    p.cond F x f = p.cond F x g :=
  le_antisymm (p.cond_mono F x fun w hw => (h w hw).le)
    (p.cond_mono F x fun w hw => (h w hw).ge)

theorem cond_add (x : Ω) (f g : Ω → ℝ) :
    p.cond F x (fun w => f w + g w) = p.cond F x f + p.cond F x g := by
  simp only [cond,mul_add,p.add,add_div]

theorem cond_sub (x : Ω) (f g : Ω → ℝ) :
    p.cond F x (fun w => f w - g w) = p.cond F x f - p.cond F x g := by
  simp only [cond,mul_sub,p.sub,sub_div]

theorem cond_mul (x : Ω) (a : ℝ) (f : Ω → ℝ) :
    p.cond F x (fun w => a * f w) = a * p.cond F x f := by
  unfold cond
  simp_rw [← mul_div_assoc,← p.const_mul]
  congr 1
  exact p.congr fun _ => mul_left_comm _ _ _

theorem total (f : Ω → ℝ) : p.E (fun x => p.cond F x f) = p.E f := by
  let a (z : Ψ) := p.prob fun w => F w = z
  let t (y x : Ω) := ind (F y = F x) * (f y / a (F x))
  have eq (x : Ω) : p.cond F x f = p.E (fun y => t y x) := by
    simp only [cond,t,← mul_div_assoc]
    simp only [a,div_eq_mul_inv,p.mul_const]
  simp_rw [eq]
  rw [p.swap p (fun x y => t y x)]
  apply p.congr_on
  intro y hy
  have h (x : Ω) : t y x = ind (F x = F y) * (f y / a (F y)) := by
    by_cases e : F x = F y
    · simp [t,e]
    simp [t,e,Ne.symm e]
  simp_rw [h,p.mul_const]
  exact mul_div_cancel₀ _ (p.cell_pos F hy).ne'

end Readers.Law

end Toth34

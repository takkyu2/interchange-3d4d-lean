module

public import Toth34.Mix

/-! Heat operators on words of labeled switches. The empty word is the identity. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

structure Heat (I X : Type) where
  edge : I → Bond X
  t : I → ℝ
  valid : ∀ i, 0 ≤ t i ∧ t i ≤ 1

variable {I X : Type} [DecidableEq X]

def mark (A : Finset X) (x : X) := ind (x ∈ A)

def spike (x y : X) := ind (x = y)

omit [DecidableEq X] in
@[simp] theorem dot_spike [Fintype X] (x : X) (f : X → ℝ) :
    dot (spike x) f = f x := by simp [dot,spike,ind]

omit [DecidableEq X] in
theorem dot_mark [Fintype X] (A : Finset X) (f : X → ℝ) :
    dot (mark A) f = ∑ x ∈ A, f x := by
  unfold dot
  rw [← sum_subset (subset_univ A) (by intro x _ h; simp [mark,h])]
  exact sum_congr rfl fun _ h => by simp [mark,h]

namespace Heat
variable (H : Heat I X)

def step (i : I) := (H.edge i).mix (H.t i)
def run (l : List I) (f : X → ℝ) := l.foldl (fun g i => H.step i g) f

theorem step_mono (i : I) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) (x : X) :
    H.step i f x ≤ H.step i g x :=
  (H.edge i).mix_mono (H.valid i).1 (H.valid i).2 h x

theorem step_unit (i : I) {f : X → ℝ} (hf : UnitVal f) : UnitVal (H.step i f) :=
  (H.edge i).mix_unit (H.valid i).1 (H.valid i).2 hf

@[simp] theorem nil (f : X → ℝ) : H.run [] f = f := rfl

@[simp] theorem cons (i : I) (l : List I) (f : X → ℝ) :
    H.run (i :: l) f = H.run l (H.step i f) := rfl

theorem append (l r : List I) (f : X → ℝ) : H.run (l ++ r) f = H.run r (H.run l f) := by
  simp only [run,List.foldl_append]

@[simp] theorem snoc (l : List I) (i : I) (f : X → ℝ) :
    H.run (l ++ [i]) f = H.step i (H.run l f) := by rw [append]; rfl

theorem mono (l : List I) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) (x : X) :
    H.run l f x ≤ H.run l g x := by
  induction l generalizing f g with
  | nil => exact h x
  | cons i l ih => exact ih (H.step_mono i h)

theorem unit (l : List I) {f : X → ℝ} (hf : UnitVal f) : UnitVal (H.run l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (H.step_unit i hf)

theorem shift (l : List I) (f g : X → ℝ) (a : ℝ) :
    H.run l (fun x => f x + a * g x) = (fun x => H.run l f x + a * H.run l g x) := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    have h : H.step i (fun x => f x + a * g x) =
        (fun x => H.step i f x + a * H.step i g x) := by
      funext x
      unfold step Bond.mix
      ring
    rw [cons,h,ih,cons,cons]

variable [Fintype X]

theorem contraction (l : List I) (f : X → ℝ) : sq (H.run l f) ≤ sq f := by
  induction l generalizing f with
  | nil => exact le_rfl
  | cons i l ih =>
    exact (ih (H.step i f)).trans ((H.edge i).contraction (H.valid i).1 (H.valid i).2 _)

theorem adjoint (l : List I) (f g : X → ℝ) : dot (H.run l f) g = dot f (H.run l.reverse g) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [cons,ih,List.reverse_cons,snoc]
    exact (H.edge i).adjoint _ _ _

theorem source (l : List I) (A : Finset X) (f : X → ℝ) :
    dot (H.run l (mark A)) f = ∑ x ∈ A, dot (H.run l (spike x)) f := by
  simp only [adjoint,dot_mark,dot_spike]

theorem ends (l m r : List I) (f : X → ℝ) :
    2 * dot f (H.run (l ++ m ++ r).reverse f) ≤ sq (H.run l f) + sq (H.run r.reverse f) := by
  rw [← H.adjoint,append,H.adjoint r,append]
  exact (dot_le_sq _ _).trans (add_le_add (H.contraction m _) le_rfl)

end Heat
end Toth34

module

public import Toth34.Graph
public import Toth34.Output

/-! Localization by domination with the original and one fresh gate per edge. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers
variable {I X : Type} [DecidableEq X]

namespace Bond

def boost (e : Bond X) (t : ℝ) (f : X → ℝ) (x : X) :=
  if e.Touch x then f x + t*f (Equiv.swap e.x e.y x) else f x

theorem boost_mono (e : Bond X) {t : ℝ} (ht : 0 ≤ t) {f g : X → ℝ}
    (h : ∀ x, f x ≤ g x) (x : X) : e.boost t f x ≤ e.boost t g x := by
  unfold boost
  split
  · exact add_le_add (h x) (mul_le_mul_of_nonneg_left (h _) ht)
  exact h x

theorem boost_ge (e : Bond X) {t : ℝ} (ht : 0 ≤ t) {f : X → ℝ}
    (h : ∀ x, 0 ≤ f x) (x : X) : f x ≤ e.boost t f x := by
  unfold boost
  split
  · exact le_add_of_nonneg_right (mul_nonneg ht (h _))
  exact le_rfl

theorem mix_le_boost (e : Bond X) {t r : ℝ} (ht : 0 ≤ t) (hr : t ≤ r)
    {f : X → ℝ} (h : ∀ x, 0 ≤ f x) (x : X) : e.mix t f x ≤ e.boost r f x := by
  by_cases a : e.Touch x
  · simp only [mix,boost,ite_eq_left a]
    exact add_le_add (mul_le_of_le_one_left (h _) (by linarith))
      (mul_le_mul_of_nonneg_right hr (h _))
  simp [boost,a,e.away a]

end Bond

/-- Read right to left on test functions. -/
def grow (edge : I → Bond X) (r : I → ℝ) (l : List I) (f : X → ℝ) :=
  l.foldr (fun i g => (edge i).boost (r i) g) f

namespace grow

variable {edge : I → Bond X} {r : I → ℝ}

@[simp] theorem nil (edge : I → Bond X) (r : I → ℝ) (f : X → ℝ) :
    grow edge r [] f = f := rfl

@[simp] theorem cons (edge : I → Bond X) (r : I → ℝ) (i : I) (l : List I) (f : X → ℝ) :
    grow edge r (i::l) f = (edge i).boost (r i) (grow edge r l f) := rfl

theorem append (l m : List I) (f : X → ℝ) :
    grow edge r (l ++ m) f = grow edge r l (grow edge r m f) := by
  simp only [grow,List.foldr_append]

theorem mono (hr : ∀ i, 0 ≤ r i) (l : List I) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) (x : X) :
    grow edge r l f x ≤ grow edge r l g x := by
  induction l generalizing x with
  | nil => exact h x
  | cons i l ih => exact (edge i).boost_mono (hr i) ih x

theorem nonneg (hr : ∀ i, 0 ≤ r i) (l : List I) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) (x : X) :
    0 ≤ grow edge r l f x := by
  induction l generalizing x with
  | nil => exact h x
  | cons i l ih => exact (ih x).trans ((edge i).boost_ge (hr i) ih x)

theorem dominates (H : Heat I X) (hr : ∀ i, H.t i ≤ r i) (l : List I)
    {f : X → ℝ} (h : ∀ x, 0 ≤ f x) (x : X) :
    H.run l.reverse f x ≤ grow H.edge r l f x := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.reverse_cons,Heat.snoc]
    exact (H.step_mono i ih x).trans ((H.edge i).mix_le_boost (H.valid i).1 (hr i)
      (grow.nonneg (fun j => (H.valid j).1.trans (hr j)) l h) x)

end grow

def extra (q : ℝ) (w : I → Bool) (i : I) := q + ind (w i = true)

namespace grow
variable [DecidableEq I] (edge : I → Bond X) (q : ℝ)

theorem ignores (i : I) (l : List I) (hi : i ∉ l) (f : X → ℝ) (x : X) :
    Ignores i (fun w => grow edge (extra q w) l f x) := by
  intro w b
  dsimp only
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨hn,hl⟩ := not_or.mp (mt List.mem_cons.mpr hi)
    have e := funext (fun y => ih hl y)
    rw [cons,cons,e]
    simp [extra,Ne.symm hn]

variable [Fintype I] (p : I → Law Bool)

theorem anneal (h : ∀ i, (p i).mass true = q) (l : List I) (hn : l.Nodup)
    (f : X → ℝ) (x : X) :
    (joint p).E (fun w => grow edge (extra q w) l f x) =
      grow edge (fun _ => 2*q) l f x := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    by_cases e : (edge i).Touch x
    case neg => simp [Bond.boost,e,ih hl]
    have r (w : I → Bool) : refresh p i (fun z => extra q z i) w = 2*q := by
      simp only [refresh,extra,Law.add,Law.const,update_self]
      simp [Law.E,ind,h,two_mul]
    simp only [cons,Bond.boost,ite_eq_left e,Law.add]
    rw [ignore_mul p i _ (ignores edge q i l hi f _)]
    simp_rw [r,Law.const_mul,ih hl]

end grow
end Toth34

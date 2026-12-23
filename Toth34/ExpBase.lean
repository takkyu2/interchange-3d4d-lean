module

public import Toth34.ReaderLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# First readings in a product experiment

A partial record A is unchanged by changing any as yet unread coordinate.
If a step A → B can add at most one coordinate, the event that i is first
read at this step does not depend on its value. This formulation permits
cycles in the wiring and arbitrary numbers of revisits.
-/

@[expose] public section
noncomputable section

open Classical Finset Function Real

namespace Toth34.Readers

variable {G V : Type*} [DecidableEq G]

abbrev Record (G V : Type*) := (G → V) → Finset G

def Stable (A : Record G V) : Prop :=
  ∀ x i, i ∉ A x → ∀ v, A (update x i v) = A x

def Recorded (A : Record G V) (f : (G → V) → ℝ) : Prop :=
  ∀ x i, i ∉ A x → ∀ v, f (update x i v) = f x

theorem Stable.hit {A : Record G V} (s : Stable A) (x : G → V) (i : G) (v : V) :
    i ∈ A (update x i v) ↔ i ∈ A x := by
  constructor
  · intro h
    by_contra e
    rw [s x i e] at h
    exact e h
  intro h
  by_contra e
  have k := s _ i e (x i)
  rw [update_idem,update_eq_self] at k
  exact e (k ▸ h)

def combine (A B : Record G V) : Record G V := fun x => A x ∪ B x

theorem Stable.combine {A B : Record G V} (a : Stable A) (b : Stable B) :
    Stable (combine A B) := by
  intro x i h v
  simp only [Readers.combine,mem_union,not_or] at h ⊢
  rw [a x i h.1,b x i h.2]

structure Step (A B : Record G V) : Prop where
  left : Stable A
  right : Stable B
  mono : ∀ x, A x ⊆ B x
  single : ∀ x i, i ∈ B x → i ∉ A x → B x = insert i (A x)

variable {A B P : Record G V}

def fresh (A B : Record G V) (i : G) (x : G → V) := i ∈ B x ∧ i ∉ A x

theorem Step.fresh_iff (h : Step A B) (x : G → V) (i : G) (v : V) :
    fresh A B i (update x i v) ↔ fresh A B i x := by
  rw [fresh,fresh,h.left.hit,h.right.hit]

theorem Step.cases (h : Step A B) (x : G → V) :
    B x = A x ∨ ∃ i, fresh A B i x := by
  by_cases hs : B x ⊆ A x
  · exact .inl (Subset.antisymm hs (h.mono x))
  exact .inr (Finset.not_subset.mp hs)

theorem Step.unique (h : Step A B) {x : G → V} {i j : G} (hi : fresh A B i x)
    (hj : fresh A B j x) : i = j := by
  have h₁ := hi.1
  rw [h.single x j hj.1 hj.2] at h₁
  exact (mem_insert.mp h₁).resolve_right hi.2

variable [Fintype G] [Fintype V] (p : G → Law V)

theorem step_sum (h : Step A B) {u : (G → V) → ℝ} (z : ∀ x, B x = A x → u x = 0) :
    (joint p).E u =
      ∑ i : G, (joint p).E (fun x => if fresh A B i x then u x else 0) := by
  rw [← Law.sum _ _ (fun i x => if fresh A B i x then u x else 0)]
  apply Law.congr
  intro x
  rcases h.cases x with e|⟨i,hi⟩
  · simp [z x e]
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hj
    exact ite_eq_right (fun h' => hj (h.unique h' hi))
  · simp

def blend (s : Finset G) (x y : G → V) (j : G) := if j ∈ s then x j else y j

def price (f : (G → V) → ℝ) (A : Record G V) (x : G → V) :=
  (joint p).E fun y => f (blend (A x) x y)

theorem price_pos {f : (G → V) → ℝ} (hf : ∀ x, 0 < f x) (A : Record G V) (x : G → V) :
    0 < price p f A x := (joint p).pos fun _ => hf _

theorem price_empty (f : (G → V) → ℝ) (x : G → V) :
    price p f (fun _ => ∅) x = (joint p).E f := by
  apply Law.congr
  intro y
  exact congrArg f (funext fun j => by simp [blend])

theorem price_recorded (f : (G → V) → ℝ) (a : Stable A) : Recorded A (price p f A) := by
  intro x i hi v
  unfold price
  rw [a _ _ hi]
  apply Law.congr
  intro y
  apply congrArg f
  funext j
  by_cases he : j = i
  · simp [blend,he,hi]
  simp [blend,update_of_ne he]

theorem price_full {f : (G → V) → ℝ} (a : Stable A) (hf : Recorded A f) (x : G → V) :
    price p f A x = f x := by
  have he (y : G → V) : f (blend (A x) x y) = f x := by
    suffices ∀ s : Finset G, ∀ z, (∀ i ∉ s, z i = x i) →
        (∀ i ∈ A x, z i = x i) → A z = A x ∧ f z = f x by
      exact (this univ _ (by simp) (fun i hi => by simp [blend,hi])).2
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro z hz _
      obtain rfl : z = x := funext fun i => hz i (notMem_empty _)
      exact ⟨rfl,rfl⟩
    | @insert i s _ ih =>
      intro z hz hs
      have h := ih (update z i (x i)) (by
        intro j hj
        by_cases e : j = i
        · simp [e]
        rw [update_of_ne e,hz j (by simp [e,hj])]) (by
          intro j hj
          by_cases e : j = i
          · simp [e]
          rw [update_of_ne e,hs _ hj])
      by_cases q : i ∈ A x
      · rwa [← hs i q,update_eq_self] at h
      have ni : i ∉ A (update z i (x i)) := h.1.symm ▸ q
      have e := (a _ _ ni (z i)).trans h.1
      have g := (hf _ _ ni (z i)).trans h.2
      simp only [update_idem,update_eq_self] at e g
      exact ⟨e,g⟩
  simp [price,he]

theorem price_step (h : Step A B) (f : (G → V) → ℝ) {x : G → V} {i : G}
    (hi : fresh A B i x) : refresh p i (price p f B) x = price p f A x := by
  have e (v : V) (y : G → V) :
      blend (B (update x i v)) (update x i v) y = blend (A x) x (update y i v) := by
    have hk := (h.fresh_iff x i v).mpr hi
    rw [h.single _ _ hk.1 hk.2,h.left x i hi.2]
    funext j
    by_cases q : j = i
    · simp [blend,q,hi.2]
    simp [blend,q,update_of_ne]
  unfold price refresh
  simp_rw [e]
  rw [← joint_refresh p i (fun y => f (blend (A x) x y))]
  unfold refresh Law.E
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  exact sum_congr rfl fun v _ => mul_left_comm _ _ _

end Toth34.Readers

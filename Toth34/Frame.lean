module

public import Toth34.Marks
public import Toth34.Cycles

/-! Finite phase slices and the two uses of the one-point estimate. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers Route

/-- Numeric restrictions for the bootstrap. They will be met at a fixed, large time. -/
structure Levels where
  p : ℝ
  δ : ℝ
  m : ℕ
  pos : 0 < δ
  small : 4096 * δ ≤ p
  lt : p < 1
  mpos : 0 < m
  moment : 2 * (1/2 : ℝ)^m < δ/8

namespace Levels
variable (a : Levels)
theorem δ_le : a.δ ≤ a.p := by linarith [a.small,a.pos]
theorem p_pos : 0 < a.p := lt_of_lt_of_le a.pos a.δ_le

def count (m : ℕ) (r : ℝ) : ℝ := 1024 * m / r
def N₀ : ℝ := count a.m a.δ

theorem N_pos : 0 < a.N₀ := div_pos (mul_pos (by norm_num)
  (Nat.cast_pos.mpr a.mpos)) a.pos

end Levels

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]

def vol (X : Type) [Fintype X] : ℝ := Fintype.card X

theorem vol_pos (X : Type) [Fintype X] [Nonempty X] : 0 < vol X :=
  Nat.cast_pos.mpr Fintype.card_pos

def face (i : I) (T : Finset X) := T.image (fun x => (i,x))
def slice (i : I) (R : Finset (I × X)) := univ.filter fun x => (i,x) ∈ R

omit [Fintype I] [Fintype X] in
@[simp] theorem in_face (i j : I) (x : X) (T : Finset X) :
    (i,x) ∈ face j T ↔ i = j ∧ x ∈ T := by simp [face,eq_comm,and_comm]

omit [Fintype I] [Fintype X] in
@[simp] theorem card_face (i : I) (T : Finset X) : (face i T).card = T.card :=
  card_image_of_injective _ fun _ _ h => congrArg Prod.snd h

omit [Fintype I] in
@[simp] theorem in_slice (i : I) (x : X) (R : Finset (I × X)) :
    x ∈ slice i R ↔ (i,x) ∈ R := by simp [slice]

omit [Fintype I] in
theorem face_sub (i : I) (T : Finset X) (R : Finset (I × X)) :
    face i T ⊆ R ↔ T ⊆ slice i R := by
  simp [subset_iff,face]

omit [Fintype I] in
theorem disjoint_face (i : I) (T : Finset X) (R : Finset (I × X)) :
    Disjoint (slice i R) T ↔ Disjoint R (face i T) := by
  simp [disjoint_right,face]

def pinLaw (X : Type) [DecidableEq X] [Fintype X] (i : I) (N : ℝ) : Law (Finset (I × X)) :=
  (chooseSet X (N / vol X)).image (face i)

def field (i : I) (N : ℝ) (x : I × X) : Law Bool :=
  if x.1 = i then Law.coin (N / vol X) else Law.coin 0

theorem pin_E (i : I) (N : ℝ) (f : Finset (I × X) → ℝ) :
    (pinLaw X i N).E f = (chooseSet X (N / vol X)).E (fun T => f (face i T)) :=
  Law.image_E _ _ _

theorem pin_marks (i : I) (N : ℝ) :
    pinLaw X i N = marks (field i N) := by
  apply marks_image _ _ (fun x => (i,x)) (fun x y e => congrArg Prod.snd e)
  · simp [field]
  rintro ⟨j,y⟩ h
  have d : j ≠ i := by rintro rfl; exact h ⟨y,rfl⟩
  simp [field,d,Law.coin]

def combineCoins (p q : Law Bool) : Law Bool where
  mass b := if b then 1 - p.mass false * q.mass false else p.mass false * q.mass false
  nonneg b := by
    cases b
    · exact mul_nonneg (p.nonneg _) (q.nonneg _)
    apply sub_nonneg.mpr
    exact (mul_le_of_le_one_left (q.nonneg false) (by linarith [p.nonneg true,p.bool_norm])).trans
      (by linarith [q.nonneg true,q.bool_norm])
  norm := by simp

theorem union_marks (p q : I × X → Law Bool) :
    (marks p).union (marks q) = marks (fun x => combineCoins (p x) (q x)) :=
  marks_union _ _ _ fun _ => rfl

/-- All sections of an invariant set of wires have the same size. -/
structure Deck (I X : Type) [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X] where
  first : I
  c : Wiring (I × X) I
  law : I → Law Bool
  balance : ∀ (w : I → Bool) (P : Finset (I × X)) (i : I),
    (slice i (dead (c.perm w) P)).card = (slice first (dead (c.perm w) P)).card

namespace Deck

variable (D : Deck I X)
def clock := joint D.law
def openSet (P : Finset (I × X)) (w : I → Bool) := dead (D.c.perm w) P

def Good (a : Levels) (P : Finset (I × X)) (w : I → Bool) : Prop :=
  ((slice D.first (D.openSet P w)).card : ℝ) ≤ a.δ * vol X

theorem good_mono {a : Levels} {P Q : Finset (I × X)} (h : P ⊆ Q) {w : I → Bool}
    (g : D.Good a P w) : D.Good a Q w := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) g
  intro x hx
  exact (in_slice _ _ _).mpr (dead_anti h ((in_slice _ _ _).mp hx))

def q (a : Levels) (N : ℝ) := (pinLaw X D.first N).E fun R =>
  D.clock.prob fun w => ¬D.Good a R w

def restricted (a : Levels) (M : Law (Finset (I × X))) (E : Finset (I × X))
    (i : I) (T : Finset X) :=
  M.E fun R => D.clock.prob fun w =>
    D.Good a (E ∪ R) w ∧ face i T ⊆ D.openSet (E ∪ R) w

def SparseBound (a : Levels) (sp : Finset X → Prop) (M : Law (Finset (I × X)))
    (E : Finset (I × X)) := ∀ i T, sp T → D.restricted a M E i T ≤ a.p ^ T.card

/-- Exact input used at both pin intensities. F is an independent field of
failure pins. Its location is coupled to the *full* pin law through the union. -/
def OnePoint (a : Levels) (sp : Finset X → Prop) :=
  ∀ (E : Finset (I × X)) (i : I) (T : Finset X) (ρ : ℝ) (A : Law (Finset (I × X))),
    sp T → T.Nonempty → a.δ ≤ ρ → ρ ≤ a.p →
    let K := Levels.count T.card ρ
    let M := A.union (pinLaw X i K)
    M.E (fun R => D.clock.prob (fun w => ¬D.Good a (E ∪ face i T ∪ R) w)) ≤ a.δ/8 →
    (∀ U, D.SparseBound a sp M (E ∪ face i T ∪ U)) →
    D.c.testMean D.law E (face i T) M ≤ ρ/2

end Deck
end Toth34

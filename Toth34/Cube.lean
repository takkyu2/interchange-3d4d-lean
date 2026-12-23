module

public import Toth34.Oscillation
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Analysis.Real.Sqrt

/-! Integer cubes and compression onto a regular grid. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

abbrev Coord (d : ℕ) := Fin d → ℤ

variable {d : ℕ} {u v w : Coord d} {r t : ℕ}

def Close (r : ℕ) (u v : Coord d) : Prop := ∀ i, |u i - v i| ≤ (r:ℤ)

namespace Close

@[refl] theorem refl (r : ℕ) (u : Coord d) : Close r u u := by
  intro i; simp

theorem symm (h : Close r u v) : Close r v u := fun i => by rw [abs_sub_comm]; exact h i

theorem mono (h : Close r u v) (e : r ≤ t) : Close t u v :=
  fun i => (h i).trans (by exact_mod_cast e)

theorem tri (h : Close r u v) (g : Close t v w) : Close (r+t) u w := by
  intro i
  rw [Nat.cast_add]
  exact (abs_sub_le _ _ _).trans (add_le_add (h i) (g i))

theorem extend (h : Close r u v) (g : Close t v w) {l : ℕ} (e : r + t ≤ l) :
    Close l u w := (h.tri g).mono e

theorem translate (h : Close r u v) (z : Coord d) : Close r (u + z) (v + z) :=
  fun i => by simpa using h i

end Close

def cube (u : Coord d) (r : ℕ) := Fintype.piFinset fun i : Fin d =>
  Icc (u i - r) (u i + r)

@[simp] theorem in_cube : v ∈ cube u r ↔ Close r u v := by
  simp only [cube,Fintype.mem_piFinset,mem_Icc,Close,abs_le]
  exact forall_congr' fun i => by omega

@[simp] theorem cube_card (u : Coord d) (r : ℕ) : (cube u r).card = (2*r+1)^d := by
  have h (i : Fin d) : (Icc (u i - r) (u i + r)).card = 2*r+1 := by
    rw [Int.card_Icc]; omega
  simp [cube,Fintype.card_piFinset,h]

def dil (r : ℕ) (u : Coord d) : Coord d := fun i => r * u i
def down (r : ℕ) (u : Coord d) : Coord d := fun i => u i / r

@[simp] theorem dil_one (u : Coord d) : dil 1 u = u := by ext; simp [dil]
@[simp] theorem down_one (u : Coord d) : down 1 u = u := by ext; simp [down]
@[simp] theorem dil_zero (r : ℕ) : dil r (0 : Coord d) = 0 := by ext; simp [dil]
theorem dil_dil (r t : ℕ) (u : Coord d) : dil r (dil t u) = dil (r*t) u := by
  ext; simp [dil,mul_assoc]

theorem Close.dilate (h : Close t u v) (r : ℕ) : Close (r*t) (dil r u) (dil r v) := by
  intro i
  simp only [dil,← mul_sub,abs_mul,Nat.abs_cast,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (h i) (by positivity)

theorem compress (hr : 0 < r) (h : Close (r*t) (dil r u) (dil r v)) : Close t u v := by
  intro i
  have b := h i
  simp only [dil,← mul_sub,abs_mul,Nat.abs_cast,Nat.cast_mul] at b
  exact le_of_mul_le_mul_left b (by positivity)

theorem round (hr : 0 < r) (u : Coord d) : Close r u (dil r (down r u)) := by
  intro i
  have h : (0:ℤ) < r := by exact_mod_cast hr
  change |u i - (r:ℤ) * (u i / r)| ≤ _
  rw [← Int.emod_def,abs_of_nonneg (Int.emod_nonneg _ h.ne')]
  exact (Int.emod_lt_of_pos _ h).le

theorem near_down (hr : 0 < r) (h : Close (r*t) u (dil r v)) :
    Close (t+1) (down r u) v :=
  compress hr ((round hr u).symm.extend h (by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]))

def bump (u : Coord d) (i : Fin d) (z : ℤ) := update u i (u i + z)

@[simp] theorem bump_same (u : Coord d) (i : Fin d) (z : ℤ) : bump u i z i = u i + z := by
  simp [bump]

theorem bump_ne (u : Coord d) {i j : Fin d} (h : j ≠ i) (z : ℤ) :
    bump u i z j = u j := by simp [bump,h]

theorem close_bump (u : Coord d) (i : Fin d) {z : ℤ} (h : |z| ≤ (r:ℤ)) :
    Close r u (bump u i z) := by
  intro j
  by_cases e : j = i
  · subst j; simpa using h
  simp [bump_ne _ e]

end Toth34.Grid

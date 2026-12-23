module

public import Toth34.Routes

/-! Switching two live paths of different exit colors preserves all dead cycles. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Route

variable {S : Type*} [DecidableEq S] {π τ : Equiv.Perm S} {x y : S} {P : Finset S}

structure Flip (π τ : Equiv.Perm S) (x y : S) : Prop where
  left : τ x = π y
  right : τ y = π x
  rest : ∀ z, z ≠ x → z ≠ y → τ z = π z

namespace Flip

variable (a : Flip π τ x y)

include a

omit [DecidableEq S] in
theorem symm : Flip τ π x y := ⟨a.right.symm,a.left.symm,fun z h k => (a.rest z h k).symm⟩

omit [DecidableEq S] in
theorem comm : Flip π τ y x := ⟨a.right,a.left,fun z h k => a.rest z k h⟩

private theorem preserve {z : S} (hx : Live π P z) (eq : exit π P z = exit π P x)
    (lt : lag π P z < lag π P x) (d : exit π P x ≠ exit π P y) :
    exit τ P z = exit π P z := by
  have he := a.rest z (by rintro rfl; exact lt_irrefl _ lt) (by rintro rfl; exact d eq.symm)
  by_cases hp : π z ∈ P
  · rw [exit_pin hp,exit_pin (π := τ) (by rwa [he]),he]
  have ls := lag_succ hx hp
  have ee := exit_forward hp
  rw [ee,exit_forward (π := τ) (by rwa [he]),he]
  exact preserve ((live_forward hp).mpr hx) (ee.symm.trans eq) (by omega) d
termination_by lag π P z

theorem colour (hx : Live π P x) (d : exit π P x ≠ exit π P y) :
    exit τ P y = exit π P x := by
  by_cases hp : π x ∈ P
  · rw [exit_pin hp,exit_pin (π := τ) (by rwa [a.right]),a.right]
  have ls := lag_succ hx hp
  have ee := exit_forward hp
  rw [ee,exit_forward (π := τ) (by rwa [a.right]),a.right]
  exact a.preserve ((live_forward hp).mpr hx) ee.symm (by omega) d

theorem new_live (hx : Live π P x) (d : exit π P x ≠ exit π P y) :
    Live τ P y := by
  by_contra h
  exact exit_none.mp ((a.colour hx d).symm.trans (exit_none.mpr h)) hx

variable [Fintype S]

theorem keeps_dead (hx : Live π P x) (hy : Live π P y) :
    dead π P ⊆ dead τ P := by
  intro z hz
  have step (w : S) (hw : w ∈ dead π P) : τ w ∈ dead π P := by
    rw [a.rest w (by rintro rfl; exact mem_dead.mp hw hx)
      (by rintro rfl; exact mem_dead.mp hw hy),dead_closed]
    exact hw
  apply mem_dead.mpr
  rintro ⟨k,hk⟩
  refine disjoint_left.mp (dead_disjoint π P) hk ?_
  clear hk
  induction k with
  | zero => exact step _ hz
  | succ k ih => rw [iterate_succ_apply']; exact step _ ih

theorem same_dead (hx : Live π P x) (hy : Live π P y)
    (d : exit π P x ≠ exit π P y) : dead π P = dead τ P :=
  Subset.antisymm (a.keeps_dead hx hy)
    (a.symm.keeps_dead (a.comm.new_live hy d.symm) (a.new_live hx d))

end Flip

/-- Exit viewed on arrival, before moving again. -/
def arrival (π : Equiv.Perm S) (P : Finset S) (z : S) : Option S :=
  if z ∈ P then some z else exit π P z

@[simp] theorem arrival_next (π : Equiv.Perm S) (P : Finset S) (z : S) :
    arrival π P (π z) = exit π P z := by
  unfold arrival
  split
  · exact (exit_pin ‹_›).symm
  exact (exit_forward ‹_›).symm

end Toth34.Route

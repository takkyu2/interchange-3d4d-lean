module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-!
# A permutation with some wires cut at pins

The wire index is read on the input side of a transition. Even when the
input already is a pin, at least one transition is taken. No clock is
resampled. Dead wires are exactly the internal cycles.
-/

@[expose] public section
noncomputable section

open Classical Finset Function

namespace Toth34.Route

variable {S : Type*} [DecidableEq S] (π : Equiv.Perm S) (P : Finset S)

/-- A pin is reachable in positive time. -/
def Live (x : S) : Prop := ∃ n : ℕ, π^[n] (π x) ∈ P

def lag (x : S) : ℕ := if h : Live π P x then Nat.find h else 0

/-- First exit, using none precisely for internal cycles. -/
def exit (x : S) : Option S :=
  if Live π P x then some (π^[lag π P x] (π x)) else none

variable {π P} {x : S}

theorem Live.mem (hx : Live π P x) : π^[lag π P x] (π x) ∈ P := by
  rw [lag,dite_eq_left hx]
  exact Nat.find_spec hx

theorem lag_le {k : ℕ} (hk : π^[k] (π x) ∈ P) : lag π P x ≤ k := by
  have hx : Live π P x := ⟨k,hk⟩
  rw [lag,dite_eq_left hx]
  exact Nat.find_min' hx hk

theorem exit_mem (hx : Live π P x) : ∃ y ∈ P, exit π P x = some y :=
  ⟨_,hx.mem, by rw [exit,ite_eq_left hx]⟩

theorem exit_none : exit π P x = none ↔ ¬ Live π P x := by
  simp [exit]

theorem exit_pin (h : π x ∈ P) : exit π P x = some (π x) := by
  have hx : Live π P x := ⟨0,h⟩
  have he := lag_le (π := π) (x := x) (k := 0) h
  rw [exit,ite_eq_left hx, Nat.eq_zero_of_le_zero he,iterate_zero_apply]

omit [DecidableEq S] in
theorem live_forward (h : π x ∉ P) : Live π P (π x) ↔ Live π P x := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k+1,hk⟩
  rintro ⟨_ | k,hk⟩
  · exact (h hk).elim
  exact ⟨k,hk⟩

theorem lag_succ (hx : Live π P x) (h : π x ∉ P) : lag π P x = lag π P (π x) + 1 := by
  have ha := (live_forward h).mpr hx
  have a := lag_le (π := π) (x := x) (k := lag π P (π x)+1) ha.mem
  have b := hx.mem
  cases e : lag π P x with
  | zero => rw [e] at b; exact (h b).elim
  | succ k =>
    rw [e] at b
    have t := lag_le (π := π) (x := π x) (k := k) b
    omega

theorem exit_forward (h : π x ∉ P) : exit π P x = exit π P (π x) := by
  by_cases hx : Live π P x
  · rw [exit,exit,ite_eq_left hx,ite_eq_left ((live_forward h).mpr hx), lag_succ hx h]
    rfl
  rw [exit_none.mpr hx, exit_none.mpr (mt (live_forward h).mp hx)]

variable [Fintype S]

omit [DecidableEq S] in
theorem pin_live (π : Equiv.Perm S) (h : x ∈ P) : Live π P x := by
  have hp := π.injective.mem_periodicPts x
  obtain ⟨n,hn,he⟩ := hp
  cases n with
  | zero => omega
  | succ n => exact ⟨n,show π^[n+1] x ∈ P by rw [he.eq]; exact h⟩

theorem live_iff (π : Equiv.Perm S) (P : Finset S) (x : S) :
    Live π P (π x) ↔ Live π P x := by
  by_cases h : π x ∈ P
  · exact iff_of_true (pin_live π h) ⟨0,h⟩
  exact live_forward h

theorem Live.lag_lt (hx : Live π P x) : lag π P x < Fintype.card S := by
  have hp : 0 < minimalPeriod π (π x) :=
    minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts _)
  have hm := (isPeriodicPt_minimalPeriod π (π x)).iterate_mod_apply (lag π P x)
  have h := lag_le (π := π) (x := x)
    (k := lag π P x % minimalPeriod π (π x)) (P := P) (by rw [hm]; exact hx.mem)
  exact h.trans_lt ((Nat.mod_lt _ hp).trans_le minimalPeriod_le_card)

/-- All unpinned cycles, with wire indices at all phases. -/
def dead (π : Equiv.Perm S) (P : Finset S) := univ.filter fun x => ¬Live π P x

omit [DecidableEq S] in
@[simp] theorem mem_dead : x ∈ dead π P ↔ ¬Live π P x := by simp [dead]

theorem dead_closed (π : Equiv.Perm S) (P : Finset S) (x : S) :
    π x ∈ dead π P ↔ x ∈ dead π P := by rw [mem_dead,mem_dead,live_iff]

omit [DecidableEq S] in
theorem dead_disjoint (π : Equiv.Perm S) (P : Finset S) : Disjoint P (dead π P) :=
  disjoint_left.mpr fun _ hx hy => mem_dead.mp hy (pin_live π hx)

end Toth34.Route

module

public import Toth34.Gate
public import Toth34.Heat
public import Toth34.Frame

/-! A single cycle of phases. Every gate acts only on its two spatial endpoints. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers Route

variable {I X : Type}

def trace (σ : Equiv.Perm I) (i : I) (n : ℕ) := (List.range n).map fun j => σ^[j] i

@[simp] theorem trace_zero (σ : Equiv.Perm I) (i : I) : trace σ i 0 = [] := rfl

@[simp] theorem trace_length (σ : Equiv.Perm I) (i : I) (n : ℕ) :
    (trace σ i n).length = n := by simp [trace]

theorem trace_cons (σ : Equiv.Perm I) (i : I) (n : ℕ) :
    trace σ i (n+1) = i :: trace σ (σ i) n := by
  rw [trace,List.range_succ_eq_map,List.map_cons,List.map_map]
  rfl

theorem trace_add (σ : Equiv.Perm I) (i : I) (n m : ℕ) :
    trace σ i (n + m) = trace σ i n ++ trace σ (σ^[n] i) m := by
  induction n generalizing i with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,trace_cons,trace_cons,ih]; rfl

structure Circuit (I X : Type) [Fintype I] where
  first : I
  next : Equiv.Perm I
  edge : I → Bond X
  back : ∀ i, next^[Fintype.card I] i = i
  once : ∀ i, (trace next i (Fintype.card I)).Nodup

namespace Circuit

variable [Fintype I] (C : Circuit I X)

def tour (i : I) := trace C.next i (Fintype.card I)

theorem reaches (i j : I) : ∃ k : ℕ, k < Fintype.card I ∧ C.next^[k] i = j := by
  have e : (C.tour i).toFinset = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [tour,List.toFinset_card_of_nodup (C.once i)]
  have h : j ∈ C.tour i := List.mem_toFinset.mp (by rw [e]; exact mem_univ _)
  simpa [tour,trace] using h

variable [DecidableEq I] [DecidableEq X]

def action (w : I → Bool) (i : I) : Equiv.Perm X :=
  if w i then Equiv.swap (C.edge i).x (C.edge i).y else Equiv.refl _

def perm (w : I → Bool) : Equiv.Perm (I × X) where
  toFun z := (C.next z.1,C.action w z.1 z.2)
  invFun z := (C.next.symm z.1, (C.action w (C.next.symm z.1)).symm z.2)
  left_inv := by rintro ⟨i,x⟩; simp
  right_inv := by rintro ⟨i,x⟩; simp

omit [DecidableEq I] in
@[simp] theorem perm_mk (w : I → Bool) (i : I) (x : X) :
    C.perm w (i,x) = (C.next i,C.action w i x) := rfl

omit [DecidableEq I] in
theorem fixed (w : I → Bool) (i : I) (x : X) (h : ¬ (C.edge i).Touch x) :
    C.perm w (i,x) = (C.next i,x) := by
  rw [perm_mk,action]
  split
  · rw [Equiv.swap_apply_of_ne_of_ne (not_or.mp h).1 (not_or.mp h).2]
  rfl

theorem switch (i : I) :
    Switch C.perm i (i,(C.edge i).x) (i,(C.edge i).y)
      (C.next i,(C.edge i).x) (C.next i,(C.edge i).y) := by
  constructor
  · intro w
    cases h : w i <;> simp [action,h]
  · intro w
    cases h : w i <;> simp [action,h]
  rintro w t ⟨j,z⟩ h g
  by_cases e : j = i
  · subst j
    have a : ¬ (C.edge i).Touch z := not_or.mpr
      ⟨fun hz => h (Prod.ext rfl hz),fun hz => g (Prod.ext rfl hz)⟩
    rw [C.fixed _ _ _ a,C.fixed _ _ _ a]
  simp [action,e]

def wiring : Wiring (I × X) I where
  perm := C.perm
  query z := if (C.edge z.1).Touch z.2 then some z.1 else none
  local_change := by
    rintro w k t ⟨j,z⟩ h
    by_cases e : j = k
    · subst j
      have a : ¬ (C.edge k).Touch z := by simpa using h
      rw [C.fixed _ _ _ a,C.fixed _ _ _ a]
    simp [action,e]
  capacity := by
    rintro k ⟨i,x⟩ ⟨j,y⟩ ⟨l,z⟩ hi hj hl h
    simp at hi hj hl
    obtain ⟨hx,rfl⟩ := hi
    obtain ⟨hy,rfl⟩ := hj
    obtain ⟨hz,rfl⟩ := hl
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      rcases hz with rfl | rfl <;> simp_all

variable [Fintype X]

def blocked (P : Finset (I × X)) (w : I → Bool) (i : I) := slice i (dead (C.perm w) P)

theorem carries (P : Finset (I × X)) (w : I → Bool) (i : I) (x : X) :
    C.action w i x ∈ C.blocked P w (C.next i) ↔ x ∈ C.blocked P w i := by
  simp only [blocked,in_slice]
  exact dead_closed _ _ (i,x)

theorem balance (P : Finset (I × X)) (w : I → Bool) (i j : I) :
    (C.blocked P w i).card = (C.blocked P w j).card := by
  obtain ⟨k,hk,rfl⟩ := C.reaches i j
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    refine ih.trans ?_
    let l := C.next^[k] i
    have e : (C.blocked P w l).image (C.action w l) = C.blocked P w (C.next l) := by
      ext x
      obtain ⟨z,rfl⟩ := (C.action w l).surjective x
      rw [C.carries]
      simp [mem_image]
    rw [← e,card_image_of_injective _ (C.action w l).injective]

def deck (p : I → Law Bool) : Deck I X where
  first := C.first
  c := C.wiring
  law := p
  balance w P i := C.balance P w i C.first

end Circuit
end Toth34

module

public import Toth34.Schedule

/-! One turn of the spatial permutation for each complete round of the circuit. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers

namespace Schedule

variable {I X : Type} [Fintype I] [DecidableEq I] [DecidableEq X] (S : Schedule I X)

omit [DecidableEq X] in
theorem divides (k : ℕ) (h : S.circuit.next^[k] S.circuit.first = S.circuit.first) :
    Fintype.card I ∣ k := by
  change (⇑S.order.formPerm)^[k] (S.order[0]'(S.nonempty)) = (S.order[0]'(S.nonempty)) at h
  rw [← Equiv.Perm.coe_pow,List.formPerm_pow_apply_getElem _ S.nodup,
    S.nodup.getElem_inj_iff,zero_add] at h
  rw [← S.length]
  exact Nat.dvd_of_mod_eq_zero h

def spatial (w : I → Bool) (x : X) : X := S.order.foldl (fun y i => S.circuit.action w i y) x

theorem follow (w : I → Bool) (n : ℕ) (i : I) (x : X) :
    (S.circuit.perm w)^[n] (i,x) = (S.circuit.next^[n] i,
      (trace S.circuit.next i n).foldl (fun y j => S.circuit.action w j y) x) := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply,Circuit.perm_mk,ih,trace_cons,List.foldl_cons]
    rfl

theorem repeat_period (w : I → Bool) (n : ℕ) (x : X) :
    (S.circuit.perm w)^[Fintype.card I * n] (S.circuit.first,x) =
      (S.circuit.first,(S.spatial w)^[n] x) := by
  rw [iterate_mul]
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply,follow,S.circuit.back,
      show trace S.circuit.next S.circuit.first (Fintype.card I) = S.order from S.first_tour,ih]
    rfl

variable [Fintype X]

theorem paired_eq (p : I → Law Bool) (w : I → Bool) :
    (S.circuit.deck p).paired w = pairMass univ (S.spatial w) := by
  have e (x : X) : (S.circuit.deck p).companions w x = orbitIn univ (S.spatial w) x := by
    ext y
    simp only [Deck.companions,orbitIn,mem_filter,mem_univ,true_and]
    change (∃ k, (S.circuit.perm w)^[k] (S.circuit.first,x) = (S.circuit.first,y)) ↔ _
    constructor
    · rintro ⟨k,hk⟩
      have h := hk
      rw [S.follow] at h
      obtain ⟨n,rfl⟩ := S.divides k (Prod.mk.inj h).1
      rw [repeat_period] at hk
      exact ⟨n,(Prod.mk.inj hk).2⟩
    rintro ⟨n,hn⟩
    exact ⟨_,(S.repeat_period w n x).trans (by rw [hn])⟩
  simp only [Deck.paired,pairMass,vol,e,card_univ]

end Schedule

theorem pairMass_subtype {Y : Type} (V : Finset Y) (f : ↥V → ↥V) (g : Y → Y)
    (h : ∀ x : V, (f x).val = g x.val) :
    pairMass univ f = pairMass V g := by
  have iter (n : ℕ) (x : V) : (f^[n] x).val = g^[n] x.val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',h,ih,iterate_succ_apply']
  have e (x : V) : (orbitIn univ f x).card = (orbitIn V g x.val).card := by
    apply card_bij (fun y _ => y.val)
    · intro y hy
      obtain ⟨n,rfl⟩ := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨Subtype.property _,n,(iter n x).symm⟩
    · intro a _ b _ h'
      exact Subtype.ext h'
    intro y hy
    obtain ⟨n,hn⟩ := (mem_filter.mp hy).2
    exact ⟨f^[n] x,mem_filter.mpr ⟨mem_univ _,n,rfl⟩,(iter n x).trans hn⟩
  simp only [pairMass,e,card_univ,Fintype.card_coe]
  rw [← Finset.sum_coe_sort V (fun x => ((orbitIn V g x).card:ℝ))]

end Toth34

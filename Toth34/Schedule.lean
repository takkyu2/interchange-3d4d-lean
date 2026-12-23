module

public import Toth34.Windows
public import Mathlib.GroupTheory.Perm.List

/-! Reading a complete linear schedule as a circular circuit at every possible phase. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

variable {I X : Type}

def copies {Y : Type} (n : ℕ) (l : List Y) := (List.replicate n l).flatten

namespace copies
variable {Y : Type}

@[simp] theorem zero (l : List Y) : copies 0 l = [] := rfl

theorem succ (n : ℕ) (l : List Y) : copies (n+1) l = l ++ copies n l := by
  simp [copies,List.replicate_succ]

theorem add (m n : ℕ) (l : List Y) : copies (m+n) l = copies m l ++ copies n l := by
  simp only [copies,List.replicate_add,List.flatten_append]

theorem shift (l : List Y) (n : ℕ) :
    (copies n l).rotate 1 = copies n (l.rotate 1) := by
  cases l with
  | nil => simp [copies]
  | cons a l =>
    have e (k : ℕ) : copies k (a::l) ++ [a] = a :: copies k (l ++ [a]) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [succ,succ,List.append_assoc,ih]; simp
    cases n with
    | zero => rfl
    | succ n =>
      rw [succ,succ,List.rotate_cons_succ,List.rotate_zero,List.cons_append,
        List.rotate_cons_succ,List.rotate_zero,List.append_assoc,e]
      simp

theorem rotate (l : List Y) (n j : ℕ) : (copies n l).rotate j = copies n (l.rotate j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [← List.rotate_rotate,ih,shift,List.rotate_rotate]

theorem chunks (f : I → Y) (b : List Y) {n : ℕ} {l : List I}
    (e : l.map f = copies n b) :
    ∃ L : List (List I), L.length = n ∧ (∀ w ∈ L, w.map f = b) ∧ L.flatten = l := by
  induction n generalizing l with
  | zero =>
    simp only [zero,List.map_eq_nil_iff] at e
    exact ⟨[],rfl,by simp,e.symm⟩
  | succ n ih =>
    rw [succ] at e
    obtain ⟨v,t,rfl,hv,ht⟩ := List.map_eq_append_iff.mp e
    obtain ⟨L,hL,hl,rfl⟩ := ih ht
    exact ⟨v::L,by simp [hL],by simp [hv]; exact hl,rfl⟩

end copies

structure Schedule (I X : Type) where
  order : List I
  nonempty : 0 < order.length
  edge : I → Bond X
  nodup : order.Nodup
  all : ∀ i, i ∈ order

namespace Schedule
variable [Fintype I] [DecidableEq I] (S : Schedule I X)

theorem length : S.order.length = Fintype.card I := by
  have e : S.order.toFinset = univ :=
    eq_univ_of_forall fun i => List.mem_toFinset.mpr (S.all i)
  rw [← List.toFinset_card_of_nodup S.nodup,e,card_univ]

theorem turn (j : ℕ) (h : j < S.order.length) :
    trace S.order.formPerm S.order[j] (Fintype.card I) = S.order.rotate j := by
  rw [← S.length]
  refine List.ext_getElem (by simp) ?_
  intro i hi hj
  simp only [trace,List.getElem_map,List.getElem_range,← Equiv.Perm.coe_pow,
    List.formPerm_pow_apply_getElem _ S.nodup,List.getElem_rotate]
  congr 1
  rw [add_comm j i]

def circuit : Circuit I X where
  first := S.order[0]'(S.nonempty)
  next := S.order.formPerm
  edge := S.edge
  back i := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (S.all i)
    rw [← Equiv.Perm.coe_pow,← S.length,List.formPerm_pow_apply_getElem _ S.nodup]
    simp [Nat.mod_eq_of_lt hj]
  once i := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (S.all i)
    rw [S.turn]
    exact (List.rotate_perm S.order j).nodup_iff.mpr S.nodup

theorem first_tour : S.circuit.tour S.circuit.first = S.order :=
  (S.turn 0 S.nonempty).trans (List.rotate_zero _)

theorem windows {G : Ground X} (b : List (Bond X)) (hb : b.Perm G.edges.toList)
    {N n : ℕ} (e : S.order.map S.edge = copies N b) (hn : 2*n ≤ N) :
    Windows S.circuit G n := by
  intro i
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (S.all i)
  have h : (S.circuit.tour S.order[j]).map S.edge = copies N (b.rotate j) := by
    change (trace S.order.formPerm _ _).map _ = _
    rw [S.turn,List.map_rotate,e,copies.rotate]
  rw [show N = n + (N-2*n) + n by omega,copies.add,copies.add] at h
  obtain ⟨lm,r,e₁,h₁,h₂⟩ := List.map_eq_append_iff.mp h
  obtain ⟨l,m,e₂,hl,_⟩ := List.map_eq_append_iff.mp h₁
  obtain ⟨L,ln,ls,le⟩ := copies.chunks _ _ hl
  obtain ⟨R,rn,rs,re⟩ := copies.chunks _ _ h₂
  have bp := (List.rotate_perm b j).trans hb
  refine ⟨L,(R.map List.reverse).reverse,m,ln,by simp [rn],?_,?_,?_⟩
  · intro u hu
    change (u.map S.edge).Perm _
    rw [ls u hu]
    exact bp
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hu)
    apply Ground.Sweep.rev
    change (v.map S.edge).Perm _
    rw [rs _ hv]
    exact bp
  rw [← List.reverse_flatten,List.reverse_reverse,re,le,e₁,e₂]

end Schedule
end Toth34

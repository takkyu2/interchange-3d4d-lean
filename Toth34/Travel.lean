module

public import Toth34.PeriodEnergy
public import Toth34.Graph

/-! Concatenated segments of a directed tour, in either time direction. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers Route

variable {I X : Type} [Fintype I] (C : Circuit I X)

namespace Circuit

def start (rev : Bool) (i : I) := if rev then C.next i else i
def finish (rev : Bool) (i : I) := if rev then i else C.next i

inductive Segment (C : Circuit I X) (rev : Bool) : I → List I → I → Prop where
  | nil (i : I) : Segment C rev i [] i
  | cons {i l k} (h : Segment C rev (C.finish rev i) l k) :
      Segment C rev (C.start rev i) (i :: l) k

variable {C} {rev : Bool} {l m : List I} {i j k : I}

theorem Segment.append (a : C.Segment rev i l j) (b : C.Segment rev j m k) :
    C.Segment rev i (l ++ m) k := by
  induction a with
  | nil => exact b
  | cons h ih => exact .cons (ih b)

theorem Segment.split (a : C.Segment rev i (l ++ m) k) :
    ∃ j, C.Segment rev i l j ∧ C.Segment rev j m k := by
  induction l generalizing i with
  | nil => exact ⟨i,.nil _,a⟩
  | cons x l ih =>
    cases a with
    | cons h =>
      obtain ⟨y,hy,hm⟩ := ih h
      exact ⟨y,.cons hy,hm⟩

theorem Segment.reverse (a : C.Segment false i l j) : C.Segment true j l.reverse i := by
  induction a with
  | nil => exact .nil _
  | @cons x l k h ih =>
    rw [List.reverse_cons]
    exact ih.append (.cons (.nil _))

theorem full (C : Circuit I X) (i : I) : C.Segment false i (C.tour i) i := by
  have e (n : ℕ) (j : I) : C.Segment false j (trace C.next j n) (C.next^[n] j) := by
    induction n generalizing j with
    | zero => exact .nil _
    | succ n ih =>
      rw [trace_cons]
      exact .cons (ih (C.next j))
  have h := e (Fintype.card I) i
  rw [C.back] at h
  exact h

variable [DecidableEq I] [Fintype X] [DecidableEq X] (C)
  (p : I → Law Bool) (P : Finset (I × X)) (w : I → Bool)

def OnFree (O : Finset X) (f : X → ℝ) : Prop := ∀ y ∈ O, f y = 0

omit [Fintype X] [DecidableEq X] in
theorem OnFree.spike {x : X} {O : Finset X} (h : x ∉ O) : OnFree O (spike x) := by
  intro y hy
  exact ind_false (fun e => h (e.symm ▸ hy))

theorem carry_step (rev : Bool) (i : I) (f : X → ℝ)
    (h : OnFree (C.blocked P w (C.start rev i)) f) :
    OnFree (C.blocked P w (C.finish rev i)) ((C.heat p P w).step i f) := by
  intro y hy
  have inv (x : X) : C.action w i (C.action w i x) = x := by
    unfold action; split <;> simp
  have hm : C.action w i y ∈ C.blocked P w (C.start rev i) := by
    cases rev
    · exact (C.carries P w i _).mp (by rw [inv]; exact hy)
    · exact (C.carries P w i _).mpr hy
  by_cases a : C.free P w i
  · have hn : ¬ (C.edge i).Touch y := by
      have hv : ∀ z ∈ C.blocked P w i, ¬ (C.edge i).Touch z := by
        intro z hz
        rintro (rfl|rfl)
        · exact a.1 hz
        exact a.2 hz
      cases rev
      · have t := hv _ hm
        intro he
        apply t
        unfold action
        split
        · rcases he with rfl|rfl <;> simp [Bond.Touch]
        exact he
      exact hv _ hy
    have eq : C.action w i y = y := congrArg Prod.snd (C.fixed w i y hn)
    rw [eq] at hm
    simp only [Heat.step,heat,Bond.away _ hn,h y hm]
  have hx := h _ hm
  cases e : w i <;> simp [Heat.step,Bond.mix,heat,action,e,a] at hx ⊢ <;> exact hx

theorem carry (a : C.Segment rev i l j) (f : X → ℝ)
    (h : OnFree (C.blocked P w i) f) :
    OnFree (C.blocked P w j) ((C.heat p P w).run l f) := by
  induction a generalizing f with
  | nil => exact h
  | cons _ ih => exact ih _ (C.carry_step _ _ _ _ _ f h)

theorem quiet (a : C.Segment rev i l j) (hq : ∀ s ∈ l, w s = false) :
    C.blocked P w i = C.blocked P w j ∧
      ∀ s ∈ l, C.blocked P w s = C.blocked P w i := by
  induction a with
  | nil => simp
  | @cons s l j a ih =>
    obtain ⟨e,h⟩ := ih (fun z hz => hq z (by simp [hz]))
    have g : C.blocked P w (C.next s) = C.blocked P w s := by
      ext y
      simpa [action,hq s (by simp)] using C.carries P w s y
    have eq : C.blocked P w (C.start rev s) = C.blocked P w s := by cases rev <;> simp [start,g]
    have eq' : C.blocked P w (C.finish rev s) = C.blocked P w s := by cases rev <;> simp [finish,g]
    rw [eq]
    refine ⟨eq'.symm.trans e,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · rfl
    exact (h z hz).trans eq'

end Circuit
end Toth34

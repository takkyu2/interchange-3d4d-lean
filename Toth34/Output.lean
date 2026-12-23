module

public import Toth34.Circuit

/-! One-point exit probabilities conditional on the complete collection of unpinned wires. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers Route

namespace Circuit

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Circuit I X) (p : I → Law Bool) (P B : Finset (I × X)) (ω : I → Bool)

def free (i : I) : Prop :=
  (C.edge i).x ∉ C.blocked P ω i ∧ (C.edge i).y ∉ C.blocked P ω i

def heat : Heat I X where
  edge := C.edge
  t i := if C.free P ω i then (p i).mass true else ind (ω i = true)
  valid i := by
    split
    · exact ⟨(p i).nonneg _,by linarith [(p i).bool_norm,(p i).nonneg false]⟩
    exact ind_mem _

def exposed (w : I → Bool) := dead (C.perm w) P

def payoff (B : Finset (I × X)) (z : Option (I × X)) := ind (z ∈ B.image some)

def before (i : I) (x : X) :=
  (joint p).cond (C.exposed P) ω (fun w => payoff B (arrival (C.perm w) P (i,x)))

def after (i : I) (x : X) :=
  (joint p).cond (C.exposed P) ω (fun w => payoff B (Route.exit (C.perm w) P (i,x)))

theorem before_unit (h : 0 < (joint p).mass ω) (i : I) :
    UnitVal (C.before p P B ω i) := by
  intro x
  exact ⟨((joint p).cond_const (C.exposed P) h 0).symm.le.trans
    (Law.cond_mono _ _ _ fun _ _ => (ind_mem _).1),
    (Law.cond_mono _ _ _ (g := fun _ => 1) fun _ _ => (ind_mem _).2).trans_eq
      ((joint p).cond_const (C.exposed P) h 1)⟩

theorem after_unit (h : 0 < (joint p).mass ω) (i : I) :
    UnitVal (C.after p P B ω i) := by
  intro x
  exact ⟨((joint p).cond_const (C.exposed P) h 0).symm.le.trans
    (Law.cond_mono _ _ _ fun _ _ => (ind_mem _).1),
    (Law.cond_mono _ _ _ (g := fun _ => 1) fun _ _ => (ind_mem _).2).trans_eq
      ((joint p).cond_const (C.exposed P) h 1)⟩

theorem pin_value (h : 0 < (joint p).mass ω) {i : I} {x : X} (hx : (i,x) ∈ P) :
    C.before p P B ω i x = ind ((i,x) ∈ B) := by
  simp only [before,arrival,ite_eq_left hx,payoff]
  rw [Law.cond_const _ _ h]
  simp

theorem lower (h : 0 < (joint p).mass ω) {i : I} {x : X} (hx : (i,x) ∉ B) :
    C.before p P B ω i x ≤ C.after p P B ω i x := by
  by_cases hp : (i,x) ∈ P
  · rw [C.pin_value _ _ _ _ h hp,ind_false hx]
    exact (C.after_unit p P B ω h i x).1
  simp only [before,arrival,ite_eq_right hp,after,le_refl]

theorem sends {i : I} {x y : X}
    (he : ∀ w, C.exposed P w = C.exposed P ω → C.perm w (i,x) = (C.next i,y)) :
    C.after p P B ω i x = C.before p P B ω (C.next i) y := by
  apply Law.cond_congr
  intro w hw
  rw [← he w hw,arrival_next]

theorem forced (i : I) (x : X) (a : ¬ C.free P ω i) :
    C.after p P B ω i x = C.before p P B ω (C.next i) (C.action ω i x) := by
  by_cases hx : x ∈ C.blocked P ω i
  · have h₁ := (in_slice _ _ _).mp hx
    have h₂ := (in_slice _ _ _).mp ((C.carries P ω i x).mpr hx)
    apply Law.cond_congr
    intro w hw
    unfold exposed at hw
    rw [← hw] at h₁ h₂
    rw [arrival,ite_eq_right (show (C.next i,C.action ω i x) ∉ P from
      fun h => disjoint_left.mp (dead_disjoint _ _) h h₂),
      exit_none.mpr (mem_dead.mp h₁),exit_none.mpr (mem_dead.mp h₂)]
  apply C.sends
  intro w hw
  change _ = C.perm ω (i,x)
  by_cases ht : (C.edge i).Touch x
  case neg => rw [C.fixed _ _ _ ht,C.fixed _ _ _ ht]
  rcases ht with rfl|rfl
  · have hy : (C.edge i).y ∈ C.blocked P ω i := by
      by_contra hy
      exact a ⟨hx,hy⟩
    exact (C.switch i).determined P ω (mt (in_slice _ _ _).mpr hx)
      ((in_slice _ _ _).mp hy) w hw
  have hy : (C.edge i).x ∈ C.blocked P ω i := by
    by_contra hy
    exact a ⟨hy,hx⟩
  exact (C.switch i).comm.determined P ω (mt (in_slice _ _ _).mpr hx)
    ((in_slice _ _ _).mp hy) w hw

theorem harmonic (i : I) :
    C.after p P B ω i = (C.heat p P ω).step i (C.before p P B ω (C.next i)) := by
  funext x
  by_cases a : C.free P ω i
  case neg =>
    rw [C.forced _ _ _ _ i x a]
    cases e : ω i <;> simp [Heat.step,heat,Bond.mix,a,action,e]
  have hx := mt (in_slice _ _ _).mpr a.1
  have hy := mt (in_slice _ _ _).mpr a.2
  change _ = (C.edge i).mix (if C.free P ω i then (p i).mass true else ind (ω i = true))
    (C.before p P B ω (C.next i)) x
  rw [ite_eq_left a]
  by_cases ht : (C.edge i).Touch x
  case neg =>
    rw [Bond.away _ ht]
    exact C.sends _ _ _ _ fun w _ => C.fixed w i x ht
  rcases ht with rfl|rfl
  · rw [Bond.mix_x]
    exact (C.switch i).harmonic P (payoff B) p ω hx hy
  rw [Bond.mix_y]
  exact (C.switch i).comm.harmonic P (payoff B) p ω hy hx

end Circuit
end Toth34

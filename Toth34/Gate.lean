module

public import Toth34.Flip
public import Toth34.Observe

/-! Conditional one-point equation from a local switch, with the dead wires exposed. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers Route

namespace Route
variable {S : Type*} [DecidableEq S] [Fintype S] {π τ : Equiv.Perm S} {x y : S}
  (P O : Finset S) (b : Option S → ℝ)

/-- Subtract *after* the gate, at fixed destinations. -/
def gap (π : Equiv.Perm S) (u v : S) :=
  ind (dead π P = O) * (b (arrival π P v) - b (arrival π P u))

theorem Flip.nonzero (a : Flip π τ x y) (hx : x ∉ O) (hy : y ∉ O)
    (h : gap P O b π (π x) (π y) ≠ 0) :
    gap P O b τ (π x) (π y) = gap P O b π (π x) (π y) := by
  have he : dead π P = O := by
    by_contra hn
    exact h (by simp [gap,hn])
  have lx : Live π P x := not_not.mp (mt mem_dead.mpr (he.symm ▸ hx))
  have ly : Live π P y := not_not.mp (mt mem_dead.mpr (he.symm ▸ hy))
  have d : Route.exit π P x ≠ Route.exit π P y := by
    intro t
    exact h (by simp [gap,t])
  have t : dead τ P = O := (a.same_dead lx ly d).symm.trans he
  have e₁ : arrival τ P (π x) = Route.exit π P x := by
    rw [← a.right,arrival_next,a.colour lx d]
  have e₂ : arrival τ P (π y) = Route.exit π P y := by
    rw [← a.left,arrival_next,a.comm.colour ly d.symm]
  simp [gap,t,he,e₁,e₂]

theorem Flip.gap_eq (a : Flip π τ x y) (hx : x ∉ O) (hy : y ∉ O) :
    gap P O b τ (π x) (π y) = gap P O b π (π x) (π y) := by
  by_cases h : gap P O b π (π x) (π y) = 0
  case neg => exact a.nonzero P O b hx hy h
  by_cases h' : gap P O b τ (π x) (π y) = 0
  · exact h'.trans h.symm
  have e := a.symm.comm.nonzero P O b hy hx (by rwa [a.right,a.left])
  rw [a.right,a.left] at e
  exact e.symm

end Route

variable {S G : Type*} [DecidableEq S] [DecidableEq G]

/-- The two physical destinations are labeled in the false state. -/
structure Switch (π : (G → Bool) → Equiv.Perm S) (k : G) (x y u v : S) : Prop where
  fst : ∀ w, π w x = if w k then v else u
  snd : ∀ w, π w y = if w k then u else v
  rest : ∀ w t z, z ≠ x → z ≠ y → π (update w k t) z = π w z

namespace Switch

variable {π : (G → Bool) → Equiv.Perm S} {k : G} {x y u v : S}
  (a : Switch π k x y u v)

include a

omit [DecidableEq S] in
theorem comm : Switch π k y x v u :=
  ⟨a.snd,a.fst,fun w t z h j => a.rest w t z j h⟩

omit [DecidableEq S] in
theorem flip (w : G → Bool) :
    Flip (π (update w k false)) (π (update w k true)) x y := by
  refine ⟨by simp [a.fst,a.snd],by simp [a.fst,a.snd],?_⟩
  intro z h j
  rw [a.rest w _ z h j,a.rest w _ z h j]

variable [Fintype S] (P O : Finset S) (b : Option S → ℝ)

theorem gap_ignores (hx : x ∉ O) (hy : y ∉ O) :
    Ignores k (fun w => gap P O b (π w) u v) := by
  intro w t
  have h := (a.flip w).gap_eq P O b hx hy
  simp only [a.fst,a.snd,update_self,Bool.false_eq_true,ite_false] at h
  have d (j : Bool) : gap P O b (π (update w k j)) u v =
      gap P O b (π (update w k false)) u v := by
    cases j
    · rfl
    exact h
  have dw := d (w k)
  rw [update_eq_self] at dw
  exact (d t).trans dw.symm


variable [Fintype G] (p : G → Law Bool) (ω : G → Bool)

theorem harmonic (hx : x ∉ dead (π ω) P) (hy : y ∉ dead (π ω) P) :
    (joint p).cond (fun w => dead (π w) P) ω (fun w => b (Route.exit (π w) P x)) =
      (1 - (p k).mass true) *
        (joint p).cond (fun w => dead (π w) P) ω (fun w => b (arrival (π w) P u)) +
      (p k).mass true *
        (joint p).cond (fun w => dead (π w) P) ω (fun w => b (arrival (π w) P v)) := by
  let O := dead (π ω) P
  let f (w : G → Bool) := ind (w k = true)
  have e (w : G → Bool) :
      ind (dead (π w) P = O) * b (Route.exit (π w) P x) =
      ind (dead (π w) P = O) * b (arrival (π w) P u) + f w * gap P O b (π w) u v := by
    rw [← arrival_next (π w) P x,a.fst]
    cases h : w k <;> simp [gap,f,h]
    ring
  have ef (w : G → Bool) : refresh p k f w = (p k).mass true := by
    simp [refresh,Law.E,f]
  have h := ignore_mul p k f (a.gap_ignores P O b hx hy)
  simp_rw [ef] at h
  rw [Law.const_mul] at h
  unfold Law.cond
  change (joint p).E (fun w => ind (dead (π w) P = O) * _) / _ = _
  simp_rw [e,Law.add,h]
  simp only [gap, mul_sub,Law.sub,O]
  ring

omit [Fintype G] in
theorem determined (hx : x ∉ dead (π ω) P) (hy : y ∈ dead (π ω) P)
    (w : G → Bool) (hw : dead (π w) P = dead (π ω) P) : π w x = π ω x := by
  have h : π w x ∉ dead (π ω) P := by rw [← hw,dead_closed,hw]; exact hx
  have h' : π ω y ∈ dead (π ω) P := (dead_closed _ _ _).mpr hy
  rw [a.fst] at h
  rw [a.snd] at h'
  rw [a.fst,a.fst]
  cases t : w k <;> cases r : ω k <;> simp [t,r] at h h' ⊢ <;> contradiction

end Switch
end Toth34

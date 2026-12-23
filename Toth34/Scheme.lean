module

public import Toth34.Tracks
public import Toth34.ReadProduct

/-!
# Finite directed wiring with two-port independent switches

A configuration is a single permutation on all wires. A deterministic
transition has query none. The two changing transitions for a switch
are its only possible queries. Unused switches and direct wires are legal.
-/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

structure Wiring (S G : Type*) [DecidableEq G] where
  perm : (G → Bool) → Equiv.Perm S
  query : S → Option G
  local_change : ∀ w k v u, query u ≠ some k → perm (update w k v) u = perm w u
  capacity : ∀ k u v z, query u = some k → query v = some k → query z = some k →
    u ≠ v → z = u ∨ z = v

namespace Wiring
open Readers Route

variable {S G : Type*} [DecidableEq S] [DecidableEq G] (c : Wiring S G) (P : Finset S)

/-- Freeze on the input wire whose output is a pin. -/
def move (w : G → Bool) (x : S) :=
  if c.perm w x ∈ P then x else c.perm w x

def atStep (i : S) (w : G → Bool) (n : ℕ) := (c.move P w)^[n] i

def asked (x : S) : Finset G := (c.query x).toFinset

def seen (i : S) (n : ℕ) (w : G → Bool) : Finset G :=
  (range n).biUnion fun k => c.asked (c.atStep P i w k)

omit [DecidableEq S] in
@[simp] theorem asked_mem (x : S) (k : G) :
    k ∈ c.asked x ↔ c.query x = some k := by simp [asked]

theorem seen_succ (i : S) (n : ℕ) (w : G → Bool) :
    c.seen P i (n+1) w = c.seen P i n w ∪ c.asked (c.atStep P i w n) := by
  simp [seen, range_add_one,biUnion_insert,union_comm]

theorem at_succ (i : S) (w : G → Bool) (n : ℕ) :
    c.atStep P i w (n+1) = c.move P w (c.atStep P i w n) := by
  rw [atStep,iterate_succ_apply']; rfl

theorem visited (i : S) (w : G → Bool) (n : ℕ) :
    Visit (c.perm w) P i (c.atStep P i w n) := by
  induction n with
  | zero => exact .source
  | succ n ih =>
    rw [at_succ,move]
    split
    · exact ih
    rename_i h
    exact ih.advance h

theorem fixed (i : S) (n : ℕ) (w : G → Bool) (k : G)
    (h : k ∉ c.seen P i n w) (v : Bool) :
    c.seen P i n (update w k v) = c.seen P i n w ∧
      c.atStep P i (update w k v) n = c.atStep P i w n := by
  induction n with
  | zero => simp [seen,atStep]
  | succ n ih =>
    rw [seen_succ,mem_union,not_or,asked_mem] at h
    obtain ⟨a,b⟩ := ih h.1
    rw [seen_succ, seen_succ, a,b,at_succ,at_succ,b,move,move,c.local_change _ _ _ _ h.2]
    exact ⟨rfl,rfl⟩

def program (i : S) : Program G Bool where
  seen := c.seen P i
  init := by funext w; simp [seen]
  step n := by
    refine ⟨fun w k h v => (c.fixed P i n w k h v).1,
      fun w k h v => (c.fixed P i (n+1) w k h v).1,?_,?_⟩
    · intro w
      rw [seen_succ]; exact subset_union_left
    intro w k hk hn
    rw [seen_succ,mem_union] at hk
    have ha := (c.asked_mem _ _).mp (hk.resolve_left hn)
    rw [seen_succ]
    simp [asked,ha,union_comm]

theorem exit_at (i : S) (w : G → Bool) (n : ℕ)
    (hx : Live (c.perm w) P i) (ht : lag (c.perm w) P i ≤ n) :
    Route.exit (c.perm w) P i = some (c.perm w (c.atStep P i w n)) := by
  induction n generalizing i with
  | zero =>
    have hp := hx.mem
    rw [Nat.eq_zero_of_le_zero ht,iterate_zero_apply] at hp
    exact exit_pin hp
  | succ n ih =>
    unfold atStep
    rw [iterate_succ_apply]
    by_cases h : c.perm w i ∈ P
    · have hf : c.move P w i = i := by simp [move,h]
      rw [hf, (show IsFixedPt (c.move P w) i from hf).iterate n |>.eq]
      exact exit_pin h
    rw [exit_forward h, show c.move P w i = c.perm w i by simp [move,h]]
    rw [lag_succ hx h] at ht
    exact ih _ ((live_forward h).mpr hx) (Nat.le_of_succ_le_succ ht)

variable [Fintype S]
theorem recorded (i : S) (hi : i ∈ P) (b : Option S → ℝ) :
    Recorded ((c.program P i).seen (Fintype.card S + 1))
      (fun w => b (Route.exit (c.perm w) P i)) := by
  intro w k h v
  change k ∉ c.seen P i (Fintype.card S + 1) w at h
  rw [seen_succ,mem_union,not_or,asked_mem] at h
  have e (u) := c.exit_at P i u (Fintype.card S) (pin_live _ hi) (pin_live _ hi).lag_lt.le
  dsimp only
  rw [e,e,(c.fixed P i (Fintype.card S) w k h.1 v).2,c.local_change _ _ _ _ h.2]

omit [Fintype S] in
theorem saw {i : S} {w : G → Bool} {n : ℕ} {k : G} (h : k ∈ (c.program P i).seen n w) :
    ∃ z, Visit (c.perm w) P i z ∧ c.query z = some k := by
  obtain ⟨m,_,hm⟩ := mem_biUnion.mp h
  exact ⟨_,c.visited P i w m,(c.asked_mem _ _).mp hm⟩

theorem shared {T : Finset S} (ht : T ⊆ P) (n : ℕ) (b : Option S → ℝ)
    (hb : ∀ z, 0 < b z) : InvariantOnPairs (c.program P) n T
      (fun w => ∏ i ∈ T, b (Route.exit (c.perm w) P i)) := by
  intro i hi j hj hne w k hi' hj' v
  obtain ⟨u,hu,hq⟩ := c.saw P hi'
  obtain ⟨t,ht',hq'⟩ := c.saw P hj'
  have ne : u ≠ t := by
    rintro rfl
    exact hne (hu.unique (ht hi) (ht hj) ht')
  apply common_output ht _ b hb
  intro z hz
  apply c.local_change
  intro he
  rcases c.capacity k u t z hq hq' he ne with rfl|rfl
  · exact hz (marked_mem.mpr ⟨i,hi,hu⟩)
  · exact hz (marked_mem.mpr ⟨j,hj,ht'⟩)

variable [Fintype G]

theorem positive_product (p : G → Law Bool) {T : Finset S} (ht : T ⊆ P)
    (b : Option S → ℝ) (hb : ∀ z, 0 < b z) :
    (joint p).E (fun w => ∏ i ∈ T, b (Route.exit (c.perm w) P i)) ≤
      ∏ i ∈ T, (joint p).E (fun w => b (Route.exit (c.perm w) P i)) :=
  product_bound p (c.program P) (Fintype.card S + 1) T
    (fun i w => b (Route.exit (c.perm w) P i)) (fun _ _ _ => hb _)
    (fun i hi => c.recorded P i (ht hi) b) (c.shared P ht _ b hb)

end Wiring
end Toth34

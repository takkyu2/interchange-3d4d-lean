module

public import Toth34.Shell

/-! Safe translates of a common averaging cube in the child grid. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

variable {d N : ℕ} {X : Type} [DecidableEq X] [Fintype X] {G : Ground X} {B j : ℕ} {u v y w z : Coord d} {i : Fin d}

theorem other_axis (hd : 3 ≤ d) (i : Fin d) : ∃ k, k ≠ i :=
  Fintype.exists_ne_of_one_lt_card (by simp; omega) i

theorem plus_close (x : Coord d) (hz : z ∈ cube 0 B) : Close B x (x+z) := by
  rw [add_comm]
  simpa using (in_cube.mp hz).translate x

theorem dil_adjacent (h : Close 1 u v) (B : ℕ) : Close B (dil B u) (dil B v) := by
  simpa using h.dilate B

namespace Chart
variable (C : Chart d N G) (B : ℕ) (O : Finset X) (j : ℕ) (u : Coord d)

def failed (v : Coord d) := v ∈ region B u ∧ ¬ C.Clear B O j v

def pivot := if h : ∃ v, C.failed B O j u v then h.choose else dil B u

def shift : Coord d := fun i =>
  let a := dil B u i
  if C.pivot B O j u i ≤ a then a + 2*B else a - 2*B

def Safe (v : Coord d) (i : Fin d) := ∀ w, C.failed B O j u w → v i ≠ w i

theorem shifted : Close (2*B) (dil B u) (C.shift B O j u) := by
  intro k
  simp only [shift,Nat.cast_mul,Nat.cast_ofNat]
  split <;> rw [abs_le] <;> omega

theorem offset (hz : z ∈ cube 0 B) : Close (3*B) (dil B u) (C.shift B O j u + z) :=
  (C.shifted B O j u).extend (plus_close _ hz) (by omega)

variable {C B O j u}

theorem Clear.near_pivot (h : C.Clear B O (j+1) u) (hv : C.failed B O j u v) :
    Close 256 (C.pivot B O j u) v := by
  have a : ∃ v, C.failed B O j u v := ⟨v,hv⟩
  unfold pivot
  rw [dite_eq_left a]
  exact h.cluster a.choose_spec.1 hv.1 a.choose_spec.2 hv.2

theorem Clear.safe (h : C.Clear B O (j+1) u) (hb : 100000 ≤ B)
    (hz : z ∈ cube 0 B) (i : Fin d) : C.Safe B O j u (C.shift B O j u + z) i := by
  intro w hw
  have a := abs_le.mp (h.near_pivot hw i)
  have b := abs_le.mp (in_cube.mp hz i)
  simp only [Pi.zero_apply] at b
  simp only [Pi.add_apply,shift]
  split <;> omega

theorem Safe.clear (h : C.Safe B O j u v i) (hm : w ∈ region B u) (e : w i = v i) :
    C.Clear B O j w := by
  by_contra bad
  exact h w ⟨hm,bad⟩ e.symm

theorem shift_close (C : Chart d N G) (B : ℕ) (O : Finset X) (j : ℕ)
    (h : Close 1 u v) : Close (5*B) (C.shift B O j u) (C.shift B O j v) :=
  ((C.shifted B O j u).symm.tri (dil_adjacent h B)).extend (C.shifted B O j v) (by omega)

theorem translate_mem (C : Chart d N G) {O : Finset X} (h : Close 1 u v)
    (a : Box (C.shift B O j u) (C.shift B O j v) w) (hz : z ∈ cube 0 B) :
    w + z ∈ region B u := by
  have t := a.inside ((C.shifted B O j u).mono (show 2*B ≤ 3*B by omega))
    ((dil_adjacent h B).extend (C.shifted B O j v) (by omega))
  exact in_cube.mpr (t.extend (plus_close _ hz) (by omega))

theorem translate_clear (h : Close 1 u v) (ha : C.Clear B O (j+1) u)
    (hb : C.Clear B O (j+1) v) (bl : 100000 ≤ B)
    (a : Box (C.shift B O j u) (C.shift B O j v) w)
    {k : Fin d} (e : w i = C.shift B O j u i ∨ w k = C.shift B O j v k)
    (hz : z ∈ cube 0 B) : C.Clear B O j (w+z) := by
  rcases e with e|e
  · exact (ha.safe bl hz i).clear (C.translate_mem h a hz) (by simp [e])
  exact (hb.safe bl hz k).clear (C.translate_mem h.symm a.symm hz) (by simp [e])

end Chart
end Toth34.Grid

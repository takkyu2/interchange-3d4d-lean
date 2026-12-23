module

public import Toth34.Chart
public import Toth34.MeshTime
public import Mathlib.Data.Int.ModEq

/-! Reduction modulo the side length and the sup distance of the shortest lift. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

open Torus

variable {d L : ℕ}

def reduce (L : ℕ) (z : ℤ) : ℤ := lo L + (z - lo L) % (L+3:ℤ)

theorem reduced (z : ℤ) : lo L ≤ reduce L z ∧ reduce L z ≤ hi L := by
  have h : (0 : ℤ) < L + 3 := by omega
  unfold reduce hi
  have := Int.emod_nonneg (z - lo L) h.ne'
  have := Int.emod_lt_of_pos (z - lo L) h
  omega

theorem canonical {z : ℤ} (h : lo L ≤ z ∧ z ≤ hi L) : reduce L z = z := by
  unfold hi at h
  rw [reduce,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem residue (L : ℕ) (z : ℤ) : reduce L z ≡ z [ZMOD (L:ℤ)+3] := by
  have e : (z - lo L) % ((L:ℤ)+3) ≡ z - lo L [ZMOD (L:ℤ)+3] := by
    simp [Int.ModEq]
  simpa [reduce] using e.add_left (lo L)

def project (L : ℕ) (u : Coord d) : Point d L :=
  ⟨fun i => reduce L (u i), sites_mem.mpr (fun _ => reduced _)⟩

@[simp] theorem canonical_project (x : Point d L) : project L x.val = x :=
  Subtype.ext (funext fun i => canonical (sites_mem.mp x.property i))

theorem same {u v : Coord d} :
    project L u = project L v ↔ ∀ i, u i ≡ v i [ZMOD (L:ℤ)+3] := by
  constructor
  · intro h i
    have e : reduce L (u i) = reduce L (v i) := congrFun (congrArg Subtype.val h) i
    exact (residue L _).symm.trans (e ▸ residue L (v i))
  intro h
  apply Subtype.ext
  funext i
  exact congrArg (fun t => lo L + t) (show (u i-lo L)%((L:ℤ)+3) = (v i-lo L)%((L:ℤ)+3)
    from (h i).sub_right (lo L))

theorem short_lift {u v : Coord d} {r : ℕ} (hr : r < L+3)
    (h : Close r u v) (he : project L u = project L v) : u = v := by
  funext i
  have hd := Int.modEq_iff_dvd.mp (same.mp he i)
  have a := abs_le.mp (h i)
  rcases lt_trichotomy (u i) (v i) with hv|hv|hv
  · have := Int.le_of_dvd (by omega : 0 < v i - u i) hd
    omega
  · exact hv
  have hd' := Int.modEq_iff_dvd.mp (same.mp he.symm i)
  have := Int.le_of_dvd (by omega : 0 < u i - v i) hd'
  omega

theorem centered (x : Point d L) : Close (L+3) 0 x.val := by
  intro i
  have h := sites_mem.mp x.property i
  simp only [hi,lo] at h
  simp only [Pi.zero_apply,abs_le]
  omega

def CanLift (x y : Point d L) (r : ℕ) := ∃ v, project L v = y ∧ Close r x.val v

theorem possible (x y : Point d L) : ∃ r, CanLift x y r :=
  ⟨_,y.val,canonical_project _,(centered x).symm.tri (centered y)⟩

def gap (x y : Point d L) := Nat.find (possible x y)

theorem lifted (u : Coord d) (y : Point d L) {r : ℕ} (h : gap (project L u) y ≤ r) :
    ∃ v, project L v = y ∧ Close r u v := by
  obtain ⟨z,hz,hc⟩ := Nat.find_spec (possible (project L u) y)
  let t := u - (project L u).val
  have ht : project L (z + t) = project L z := by
    apply same.mpr
    intro i
    have a := (residue L (u i)).symm
    have b := (a.sub_right (reduce L (u i))).add_left (z i)
    simpa [t,project] using b
  refine ⟨_,ht.trans hz,?_⟩
  simpa [t] using (hc.mono h).translate t

theorem gap_le {r : ℕ} {u v : Coord d} (h : Close r u v) :
    gap (project L u) (project L v) ≤ r := by
  let t := (project L u).val - u
  apply Nat.find_min'
  refine ⟨v+t,?_,by simpa [t] using h.translate t⟩
  apply same.mpr
  intro i
  simpa [t,project] using ((residue L (u i)).sub_right (u i)).add_left (v i)

end Toth34.Grid

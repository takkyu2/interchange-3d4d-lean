module

public import Toth34.Cube

/-! The covering properties used by the spatial argument. The side length is N. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

structure Chart (d N : ℕ) {X : Type} [Fintype X] (G : Ground X) where
  proj : Coord d → X
  root : X → Coord d
  repr : ∀ x, proj (root x) = x
  height : ∀ x, Close N 0 (root x)
  project : ∀ {u v r}, Close r u v → G.dist (proj u) (proj v) ≤ r
  lift : ∀ u y {r}, G.dist (proj u) y ≤ r → ∃ v, proj v = y ∧ Close r u v
  short : ∀ {u v r}, r < N → Close r u v → proj u = proj v → u = v
  edge : ∀ u i, ∃ e ∈ G.edges, e.x = proj u ∧ e.y = proj (bump u i 1)
  volume : Fintype.card X = N ^ d

variable {d N : ℕ} {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}

def ball (G : Ground X) (x : X) (r : ℕ) := univ.filter fun y => G.dist x y ≤ r

omit [DecidableEq X] in
@[simp] theorem mem_ball {x y : X} {r : ℕ} : y ∈ ball G x r ↔ G.dist x y ≤ r := by
  simp [ball]

namespace Chart
variable (C : Chart d N G) {u v : Coord d} {x y z : X} {r s : ℕ}
omit [DecidableEq X]

theorem near (h : G.dist x y ≤ r) : ∃ v, C.proj v = y ∧ Close r (C.root x) v :=
  C.lift _ _ (by rwa [C.repr])

include C in
theorem symm (x y : X) : G.dist x y = G.dist y x := by
  have b (x y : X) : G.dist y x ≤ G.dist x y := by
    obtain ⟨v,hv,h⟩ := C.near (show G.dist x y ≤ G.dist x y from le_rfl)
    simpa [hv,C.repr] using C.project h.symm
  exact le_antisymm (b _ _) (b _ _)

include C in
theorem triangle (a : G.dist x y ≤ r) (b : G.dist y z ≤ s) : G.dist x z ≤ r+s := by
  obtain ⟨v,rfl,hv⟩ := C.near a
  obtain ⟨w,rfl,hw⟩ := C.lift v z b
  simpa [C.repr] using C.project (hv.tri hw)

include C in
theorem across (a : G.dist z x ≤ r) (b : G.dist z y ≤ s) : G.dist x y ≤ r+s :=
  C.triangle (by rwa [C.symm x z] : G.dist x z ≤ r) b

include C in
theorem diameter (x y : X) : G.dist x y ≤ 2*N := by
  simpa [C.repr,two_mul] using C.project ((C.height x).symm.tri (C.height y))

theorem local_iff (hu : Close r u v) (hr : 2*r < N) :
    G.dist (C.proj u) (C.proj v) ≤ s ↔ Close s u v := by
  refine ⟨fun h => ?_,C.project⟩
  rcases le_total r s with g|g
  · exact hu.mono g
  obtain ⟨w,hw,he⟩ := C.lift u _ h
  have eq := C.short (by omega : s+r<N) (he.symm.tri hu) hw
  exact eq ▸ he

include C in
theorem ball_card (x : X) (r : ℕ) : (ball G x r).card ≤ (2*r+1)^d := by
  have h : ball G x r ⊆ (cube (C.root x) r).image C.proj := by
    intro y hy
    obtain ⟨v,hv,he⟩ := C.near (mem_ball.mp hy)
    exact mem_image.mpr ⟨v,in_cube.mpr he,hv⟩
  exact (card_le_card h).trans (card_image_le.trans (cube_card _ _).le)

include C in
theorem vol_eq : vol X = (N:ℝ)^d := by simp [vol,C.volume]

end Chart
end Toth34.Grid

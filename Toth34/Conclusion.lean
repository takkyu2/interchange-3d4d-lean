module

public import Toth34.Powers
public import Toth34.Network
public import Toth34.MeshTime

/-! Uniform finite-volume lower bound on the physical torus. -/

@[expose] public section
noncomputable section

open Filter Toth34.Grid
namespace Toth34

set_option synthInstance.maxSize 512

theorem torus_estimates {d : ℕ} (hd : 3 ≤ d) (hu : d ≤ 4) : TorusEstimates d := by
  obtain ⟨B,hb,⟨P⟩⟩ := profile_exists
  refine ⟨P.s,P.a,?_⟩
  filter_upwards [scales hb P.a P.s.R] with L hl
  obtain ⟨hr,J,k,h,r⟩ := hl
  let C := chart d L hu
  refine ⟨ground d L hu,rfl,C.spatial h P.ample hd hu P.s P.radius hr P.power,?_⟩
  exact C.fits h hd hu P r hr

end Toth34

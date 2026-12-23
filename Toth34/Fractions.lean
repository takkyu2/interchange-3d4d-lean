module

public import Toth34.Bridge

/-! Regroup the two-point observable by distinct permutation cycles. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open MeasureTheory

variable {X : Type} {π : X → X} {V : Finset X}

theorem orbit_step (h : Injective π) (m : ∀ x ∈ V, π x ∈ V) (x : X) :
    orbitIn V π (π x) = orbitIn V π x := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨e,n,rfl⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨e,n+1,iterate_succ_apply _ _ _⟩
  apply card_le_card_of_injOn π _ h.injOn
  intro y hy
  obtain ⟨e,n,rfl⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨m _ e,n,(iterate_succ_apply _ _ _).symm.trans (iterate_succ_apply' _ _ _)⟩

variable [DecidableEq X]

theorem orbit_fiber (h : Injective π) (m : ∀ x ∈ V, π x ∈ V) (x : X) :
    V.filter (fun z => orbitIn V π z = orbitIn V π x) = orbitIn V π x := by
  ext z
  constructor
  · intro e
    obtain ⟨hz,g⟩ := mem_filter.mp e
    rw [← g]
    exact mem_filter.mpr ⟨hz,0,rfl⟩
  intro hz
  obtain ⟨e,n,rfl⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨e,?_⟩
  clear e hz
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',orbit_step h m,ih]

theorem split_by_cycle (h : Injective π) (m : ∀ x ∈ V, π x ∈ V) :
    pairMass V π = ∑ C ∈ V.image (orbitIn V π), ((C.card:ℝ) / V.card)^2 := by
  have a : ∀ x ∈ V, orbitIn V π x ∈ V.image (orbitIn V π) := fun _ hx => mem_image_of_mem _ hx
  rw [pairMass,← sum_fiberwise_of_maps_to' a (fun C => (C.card:ℝ)),sum_div]
  apply sum_congr rfl
  intro c hc
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc
  rw [sum_const,nsmul_eq_mul,orbit_fiber h m,div_pow,pow_two (↑(orbitIn V π x).card:ℝ)]

theorem cycle_fraction (d L : ℕ) (s : ℝ) :
    pairProb d s L = ∫ ω, ∑ C ∈ (sites d L).image (orbitIn (sites d L) (box s L ω)),
      ((C.card:ℝ) / ((L+3 : ℕ):ℝ)^d)^2 ∂law d s := by
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  obtain ⟨p,a⟩ := Torus.permutation s L ω
  have m (x) (hx : x ∈ sites d L) : box s L ω x ∈ sites d L := by
    by_contra bad
    exact bad ((p.1 (a _ bad)).symm ▸ hx)
  dsimp only
  rw [split_by_cycle p.1 m,(Torus.sizes d L).1,Nat.cast_pow]

end Toth34

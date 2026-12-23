module

public import Toth34.Routes
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Conservation at the cut

The marked wires are those visited from T before another pin is read.
A change wholly inside the marked wires preserves their output set.
A cycle created by such a change cancels in the product identity.
-/

@[expose] public section
noncomputable section

open Classical Finset Function

namespace Toth34.Route

variable {S : Type*} [DecidableEq S] {π τ : Equiv.Perm S} {P T : Finset S}
  {x y i j : S}

inductive Visit (π : Equiv.Perm S) (P : Finset S) (i : S) : S → Prop where
  | source : Visit π P i i
  | advance {u} : Visit π P i u → π u ∉ P → Visit π P i (π u)

omit [DecidableEq S] in
theorem Visit.unique (hi : i ∈ P) (hj : j ∈ P)
    (a : Visit π P i x) (b : Visit π P j x) : i = j := by
  induction a with
  | source =>
    cases b with
    | source => rfl
    | advance _ h => exact (h hi).elim
  | @advance u _ h ih =>
    generalize e : π u = z at b
    cases b with
    | source => exact (h (e.symm ▸ hj)).elim
    | @advance v hv _ =>
      obtain rfl := π.injective e
      exact ih hv

variable [Fintype S]

def marked (π : Equiv.Perm S) (P T : Finset S) : Finset S :=
  univ.filter (fun u => ∃ i ∈ T, Visit π P i u)

omit [DecidableEq S] in
@[simp] theorem marked_mem : x ∈ marked π P T ↔ ∃ i ∈ T, Visit π P i x := by simp [marked]

/-- The conservation equations are insensitive to any extra closed components in R. -/
structure Balance (π : Equiv.Perm S) (P T R : Finset S) : Prop where
  pins : R ∩ P = T
  inner : R \ P = (R.image π) \ P

theorem balanced (π : Equiv.Perm S) (h : T ⊆ P) : Balance π P T (marked π P T) := by
  constructor
  · ext x
    rw [mem_inter,marked_mem]
    constructor
    · rintro ⟨⟨i,hi,vi⟩,he⟩
      exact (vi.unique (h hi) he Visit.source) ▸ hi
    · exact fun hx => ⟨⟨x,hx,.source⟩,h hx⟩
  ext x
  simp only [mem_sdiff,mem_image,marked_mem]
  constructor
  · rintro ⟨⟨i,hi,hv⟩,hne⟩
    cases hv with
    | source => exact (hne (h hi)).elim
    | @advance u vu _ => exact ⟨⟨u,⟨i,hi,vu⟩,rfl⟩,hne⟩
  rintro ⟨⟨u,⟨i,hi,vu⟩,rfl⟩,hne⟩
  exact ⟨⟨i,hi,vu.advance hne⟩,hne⟩

variable {R : Finset S}

omit [Fintype S] in
theorem same_image (h : ∀ u ∉ R, τ u = π u) : R.image τ = R.image π := by
  have all (a b : Equiv.Perm S) (e : ∀ u ∉ R, a u = b u) :
      R.image a ⊆ R.image b := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨b.symm (a u),?_,b.apply_symm_apply _⟩
    by_contra k
    exact k ((a.injective ((e _ k).trans (b.apply_symm_apply _))).symm ▸ hu)
  exact Subset.antisymm (all τ π h) (all π τ fun _ t => (h _ t).symm)

omit [Fintype S] in
theorem Balance.product (h : Balance π P T R) (b : Option S → ℝ) (hb : ∀ z, 0 < b z) :
    (∏ i ∈ T, b (exit π P i)) = ∏ y ∈ R.image π ∩ P, b (some y) := by
  let u := fun y => if y ∈ P then b (some y) else b (exit π P y)
  have act (a : S) : b (exit π P a) = u (π a) := by
    unfold u
    split
    · rename_i hp; rw [exit_pin hp]
    · rename_i hp; rw [exit_forward hp]
  have e : (∏ i ∈ R, b (exit π P i)) = ∏ y ∈ R.image π, u y := by
    rw [Finset.prod_image π.injective.injOn]
    exact prod_congr rfl fun a _ => act a
  have eq : (∏ y ∈ R.image π ∩ P, u y) = ∏ y ∈ R.image π ∩ P, b (some y) :=
    prod_congr rfl fun y hy => ite_eq_left (mem_inter.mp hy).2
  have eq' : (∏ y ∈ R.image π \ P, u y) = ∏ y ∈ R \ P, b (exit π P y) := by
    rw [← h.inner]
    exact prod_congr rfl fun y hy => ite_eq_right (mem_sdiff.mp hy).2
  rw [← prod_inter_mul_prod_sdiff R P,← prod_inter_mul_prod_sdiff (R.image π) P,
    h.pins,eq,eq'] at e
  exact mul_right_cancel₀ (prod_pos (fun i _ => hb (exit π P i))).ne' e

theorem common_output (h : T ⊆ P) (eq : ∀ x ∉ marked π P T, τ x = π x)
    (b : Option S → ℝ) (hb : ∀ z, 0 < b z) :
    (∏ i ∈ T, b (exit τ P i)) = ∏ i ∈ T, b (exit π P i) := by
  have hπ := balanced π h
  have hτ : Balance τ P T (marked π P T) :=
    ⟨hπ.pins,by rw [same_image eq]; exact hπ.inner⟩
  rw [hπ.product b hb,hτ.product b hb,same_image eq]

end Toth34.Route

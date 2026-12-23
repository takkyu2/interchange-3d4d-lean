module

public import Toth34.Rect
public import Toth34.SparseTree

/-! Local Dirichlet energy at free edges. Count overlap at the first end of an edge. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

variable {d N : ℕ} {X : Type} [DecidableEq X] [Fintype X] {G : Ground X} {B j J r s t : ℕ}

def charge (G : Ground X) (O : Finset X) (f : X → ℝ) (x : X) (r : ℕ) :=
  ∑ e ∈ G.edges, ind (G.dist x e.x ≤ r) * e.cost O f

omit [Fintype X] in
theorem charge_nonneg (G : Ground X) (O : Finset X) (f : X → ℝ) (x : X) (r : ℕ) :
    0 ≤ charge G O f x r :=
  sum_nonneg fun e _ => mul_nonneg (ind_mem _).1 (e.cost_nonneg _ _)

theorem hits_sum {ι : Type} (S : Finset ι) (P : ι → Prop) [DecidablePred P] :
    ∑ i ∈ S, ind (P i) = ((S.filter P).card : ℝ) := by
  rw [← sum_boole]
  exact sum_congr rfl (fun i _ => by by_cases e : P i <;> simp [e])

namespace Chart
variable (C : Chart d N G) {x y : X} (O : Finset X) (f : X → ℝ)

theorem local_gradient (u : Coord d) (r : ℕ) :
    Gradient (fun w => Close r u w ∧ C.proj w ∉ O) (fun w => f (C.proj w))
      (Real.sqrt (charge G O f (C.proj u) r)) := by
  rintro w i ⟨hc,hx⟩ ⟨_,hy⟩
  apply Real.abs_le_sqrt
  obtain ⟨e,he,ex,ey⟩ := C.edge w i
  have q := single_le_sum (s := G.edges) (f := fun b =>
      ind (G.dist (C.proj u) b.x ≤ r) * b.cost O f)
    (fun b _ => mul_nonneg (ind_mem _).1 (b.cost_nonneg _ _)) he
  refine le_trans (le_of_eq ?_) q
  simp only [Bond.cost,ex,ey,ind_true (C.project hc),hx,hy,not_false_eq_true,
    and_self,ite_true,one_mul]

include C in
theorem charge_le (a : G.dist x y ≤ s) (b : s + r ≤ t) :
    charge G O f y r ≤ charge G O f x t := by
  apply sum_le_sum
  intro e _
  exact mul_le_mul_of_nonneg_right (ind_mono (fun h => (C.triangle a h).trans b))
    (e.cost_nonneg _ _)

variable {ι : Type}

include C in
theorem charge_sum (S : Finset ι) (p : ι → X) (K : ℕ)
    (a : ∀ i ∈ S, G.dist x (p i) ≤ s) (b : s + r ≤ t)
    (c : ∀ y, (S.filter (fun i => G.dist (p i) y ≤ r)).card ≤ K) :
    ∑ i ∈ S, charge G O f (p i) r ≤ K * charge G O f x t := by
  unfold charge
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro e _
  rw [← sum_mul,← mul_assoc,hits_sum]
  apply mul_le_mul_of_nonneg_right _ (e.cost_nonneg _ _)
  by_cases he : G.dist x e.x ≤ t
  · rw [ind_true he,mul_one]; exact_mod_cast c e.x
  have emp : S.filter (fun i => G.dist (p i) e.x ≤ r) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hs,hh⟩ := mem_filter.mp hi
    exact he ((C.triangle (a i hs) hh).trans b)
  rw [ind_false he,emp,card_empty,Nat.cast_zero,mul_zero]

include C in
theorem charge_sparse {T : Finset X} {b : ℕ} (h : Sparse G B b T) (hr : r ≤ B^j) :
    ∑ x ∈ T, charge G O f x r ≤ (6:ℝ)*b^j * G.energy O f := by
  unfold charge Ground.energy
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro e _
  rw [← sum_mul,hits_sum]
  apply mul_le_mul_of_nonneg_right _ (e.cost_nonneg _ _)
  have m : T.filter (fun x => G.dist x e.x ≤ r) ⊆ T ∩ ball G e.x (B^j) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨hx,mem_ball.mpr (by rw [C.symm]; exact he.trans hr)⟩
  exact_mod_cast (card_le_card m).trans (h e.x j)

def atBlock (C : Chart d N G) (B : ℕ) (O : Finset X) (f : X → ℝ) (j : ℕ) (u : Coord d) :=
  charge G O f (C.proj (loc B j u)) (20 * B^j)

theorem block_nonneg (j : ℕ) (u : Coord d) : 0 ≤ C.atBlock B O f j u :=
  charge_nonneg _ _ _ _ _

omit [DecidableEq X] in
theorem overlap (h : RangeOK B N J) (hj : j+1 ≤ J) (hd : d ≤ 4)
    (u : Coord d) (x : X) :
    ((cube (0 : Coord d) B).filter
      (fun z => G.dist (C.proj (loc B j (u+z))) x ≤ 20 * B^j)).card ≤ 81^4 := by
  let S := (cube (0 : Coord d) B).filter
      (fun z => G.dist (C.proj (loc B j (u+z))) x ≤ 20 * B^j)
  change S.card ≤ _
  by_cases he : S.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp he]; simp
  obtain ⟨z,hz⟩ := he
  obtain ⟨az,bz⟩ := mem_filter.mp hz
  suffices a : S ⊆ cube z 40 by
    refine (card_le_card a).trans ?_
    rw [cube_card]
    exact Nat.pow_le_pow_right (by decide : 0 < 81) hd
  intro w hw
  obtain ⟨aw,bw⟩ := mem_filter.mp hw
  have v : Close (B+B) (u+z) (u+w) := by
    rw [add_comm u z,add_comm u w]
    exact ((in_cube.mp az).symm.tri (in_cube.mp aw)).translate _
  have sl : 2 * (B^j * (B+B)) < N := by
    have e := h.atScale hj
    have p : 0 < B^(j+1) := pow_pos (by linarith [h.base]) _
    rw [mul_add,← pow_succ]
    omega
  have d0 : G.dist (C.proj (loc B j (u+z))) (C.proj (loc B j (u+w))) ≤ B^j * 40 := by
    rw [C.symm] at bz bw
    exact (C.across bz bw).trans (by omega)
  have d1 := compress (pow_pos (by linarith [h.base] : 0 < B) j)
    ((C.local_iff (v.dilate (B^j)) sl).mp d0)
  exact in_cube.mpr (fun i => by simpa using d1 i)

theorem block_sum (h : RangeOK B N J) (hj : j+1 ≤ J) (hd : d ≤ 4)
    {v u : Coord d} (a : ∀ z ∈ cube (0 : Coord d) B, u+z ∈ region B v) :
    ∑ z ∈ cube (0 : Coord d) B, C.atBlock B O f j (u+z) ≤
      (81:ℝ)^4 * C.atBlock B O f (j+1) v := by
  have g := C.charge_sum O f (cube (0 : Coord d) B)
    (fun z => C.proj (loc B j (u+z))) (81^4)
    (fun z hz => C.project (child_close (a z hz) j))
    (show 8 * B^(j+1) + 20 * B^j ≤ 20 * B^(j+1) by have := scale_growth h.base j; omega)
    (C.overlap h hj hd u)
  norm_num [atBlock] at g ⊢
  exact g

end Chart
end Toth34.Grid

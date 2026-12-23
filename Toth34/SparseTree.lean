module

public import Toth34.Witness

/-! Separated witness trees satisfy the same sparsity test at every radius. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

variable {d N : ℕ} {X : Type} [DecidableEq X] [Fintype X] {G : Ground X} {B j J : ℕ}

def loc (B j : ℕ) (u : Coord d) := dil (B^j) u

theorem child_close {u v : Coord d} (h : v ∈ region B u) (j : ℕ) :
    Close (8*B^(j+1)) (loc B (j+1) u) (loc B j v) := by
  have a := (in_cube.mp h).dilate (B^j)
  simpa only [loc,dil_dil,← pow_succ,show B^j*(8*B) = 8*B^(j+1) by ring] using a

structure RangeOK (B N J : ℕ) : Prop where
  base : 100000 ≤ B
  low : 1000*B^J ≤ N
  high : N < 1000*B*B^J

theorem RangeOK.atScale (h : RangeOK B N J) (hj : j ≤ J) : 1000 * B^j ≤ N :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by linarith [h.base]) hj)).trans h.low

theorem scale_growth (hb : 100000 ≤ B) (j : ℕ) : 100000*B^j ≤ B^(j+1) := by
  rw [pow_succ',Nat.mul_comm 100000,Nat.mul_comm B]
  exact Nat.mul_le_mul_left _ hb

namespace Chart

variable {C : Chart d N G} {A U V : Finset X} {u v w : Coord d}

def Located (C : Chart d N G) (B j : ℕ) (u : Coord d) (A : Finset X) :=
  ∀ x ∈ A, G.dist (C.proj (loc B j u)) x ≤ 16 * B^j

omit [DecidableEq X] in
theorem Located.up (a : C.Located B j v V) (hv : v ∈ region B u)
    (hb : 100000 ≤ B) : C.Located B (j+1) u V := by
  intro x hx
  exact (C.triangle (C.project (child_close hv j)) (a x hx)).trans
    (by have := scale_growth hb j; omega)

omit [DecidableEq X] in
theorem apart (h : RangeOK B N J) (hj : j+1 ≤ J)
    (a : C.Located B j v U) (b : C.Located B j w V) (hf : (v,w) ∈ forks B u)
    {x y : X} (hx : x ∈ U) (hy : y ∈ V) : 2 * B^j < G.dist x y := by
  obtain ⟨hv,he⟩ := mem_filter.mp hf
  obtain ⟨hv,hw⟩ := mem_product.mp hv
  have e := (child_close hv j).symm.tri (child_close hw j)
  have short : 2 * (8*B^(j+1)+8*B^(j+1)) < N := by
    have t := h.atScale hj
    have p : 0 < B^(j+1) := pow_pos (by linarith [h.base]) _
    omega
  by_contra! le
  have p : G.dist (C.proj (loc B j v)) (C.proj (loc B j w)) ≤ B^j*256 := by
    have z := b y hy
    rw [C.symm] at z
    exact (C.triangle (C.triangle (a x hx) le) z).trans (by omega)
  exact he (compress (pow_pos (by linarith [h.base]) _) ((C.local_iff e short).mp p))

variable (C)

include C in
theorem join (h : 0 < B) (hu : Sparse G B 2 U) (hv : Sparse G B 2 V)
    (cu : U.card = 6*2^j) (cv : V.card = 6*2^j)
    (e : ∀ x ∈ U, ∀ y ∈ V, 2*B^j < G.dist x y) :
    (U ∪ V).card = 6*2^(j+1) ∧ Sparse G B 2 (U ∪ V) := by
  have dis : Disjoint U V := disjoint_left.mpr (by
    intro x hx hy
    have t := e x hx x hy
    rw [G.self] at t
    omega)
  have c : (U ∪ V).card = 6*2^(j+1) := by
    rw [card_union_of_disjoint dis,cu,cv]; ring
  refine ⟨c,?_⟩
  intro z k
  by_cases hk : j+1 ≤ k
  · refine (card_le_card inter_subset_left).trans ?_
    rw [c]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)
  rw [union_inter_distrib_right]
  by_cases ha : (U ∩ ball G z (B^k)).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ha,empty_union]
    exact hv _ _
  obtain ⟨x,hx⟩ := ha
  have he : V ∩ ball G z (B^k) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨gu,fx⟩ := mem_inter.mp hx
    obtain ⟨gv,fy⟩ := mem_inter.mp hy
    have ht := C.across (mem_ball.mp fx) (mem_ball.mp fy)
    have lt := e x gu y gv
    have p := Nat.pow_le_pow_right h (show k ≤ j by omega)
    omega
  rw [he,union_empty]
  exact hu _ _

variable {C}

theorem witness_shape (h : RangeOK B N J) (hj : j ≤ J) (ha : A ∈ C.witnesses B j u) :
    C.Located B j u A ∧ A.card = 6*2^j ∧ Sparse G B 2 A := by
  induction j generalizing u A with
  | zero =>
    obtain ⟨ht,he⟩ := mem_powersetCard.mp ha
    refine ⟨?_,by simpa using he,sparse_small (by decide) he.le⟩
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (ht hx)
    simpa [loc] using C.project (in_cube.mp hz)
  | succ j ih =>
    rw [witnesses] at ha
    obtain ⟨⟨v,w⟩,hf,hm⟩ := mem_biUnion.mp ha
    obtain ⟨⟨U,V⟩,hg,rfl⟩ := mem_image.mp hm
    obtain ⟨hu,hv⟩ := mem_product.mp hg
    obtain ⟨lu,cu,su⟩ := ih (by omega) hu
    obtain ⟨lv,cv,sv⟩ := ih (by omega) hv
    obtain ⟨mv,mw⟩ := mem_product.mp (mem_filter.mp hf).1
    exact ⟨fun x hx => (mem_union.mp hx).elim (lu.up mv h.base x) (lv.up mw h.base x),
      C.join (by linarith [h.base]) su sv cu cv
        (fun _ hx _ hy => apart h hj lu lv hf hx hy)⟩

end Chart
end Toth34.Grid

module

public import Toth34.SparseTree

/-! Bounding bad centers by the joint sparse-test hypothesis; no conditional independence. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

open Readers

variable {d N : ℕ} {X : Type} [DecidableEq X] [Fintype X] {G : Ground X} {B J R : ℕ}

/-- Used for spatial energies too. -/
theorem geometric_le {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/2) (n : ℕ) :
    ∑ j ∈ range n, x^j ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ',pow_zero]
    simp_rw [pow_succ',← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left ih hx,hy]

theorem geom_sparse {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/2) (n : ℕ) :
    ∑ j ∈ range n, x^(2^j) ≤ 2*x := by
  have a (j : ℕ) : x^(2^j) ≤ x^j*x := by
    rw [← pow_succ]
    exact pow_le_pow_of_le_one hx (by linarith) (Nat.lt_two_pow_self (n := j))
  refine le_trans (sum_le_sum (fun j _ => a j)) ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (geometric_le hx hy _) hx

def intensity (B : ℕ) (p : ℝ) : ℝ := (branching B : ℝ)^2 * p^6

def windowCount (B : ℕ) : ℝ := ((20000*B+7:ℕ):ℝ)^4

def risk (B R : ℕ) (p : ℝ) := windowCount B * R^4 * (2 * intensity B p)

namespace Chart
variable (C : Chart d N G)

def checkAt (B R j : ℕ) (x : X) :=
  cube (down (B^j) (C.root x)) (R + 10000*B + 1)

def irregular (B J R : ℕ) (O : Finset X) (x : X) :=
  ∃ j ∈ range (J+1), ∃ u ∈ C.checkAt B R j x, ¬C.Clear B O j u

omit [DecidableEq X] in
theorem check_count (hd : d ≤ 4) (hR : 1 ≤ R) (j : ℕ) (x : X) :
    ((C.checkAt B R j x).card : ℝ) ≤ windowCount B * R^4 := by
  rw [checkAt,cube_card,windowCount,← mul_pow]
  have a : 2*(R+10000*B+1)+1 ≤ (20000*B+7)*R := by
    nlinarith [Nat.mul_le_mul_left (20000*B) hR]
  exact_mod_cast (Nat.pow_le_pow_right (by omega) hd).trans (Nat.pow_le_pow_left a 4)

theorem regular_at {O : Finset X} {x : X} {u : Coord d} {j : ℕ}
    (h : ¬ C.irregular B J R O x) (hb : 0 < B) (hj : j ≤ J)
    (he : Close (R + 10000*B*B^j) (C.root x) (loc B j u)) :
    C.Clear B O j u := by
  have bp := pow_pos hb j
  by_contra hn
  refine h ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),u,?_,hn⟩
  rw [checkAt,in_cube]
  apply near_down bp
  exact he.mono (by nlinarith [Nat.le_mul_of_pos_left R bp])

variable {Ω : Type} [Fintype Ω] (p : Law Ω) (good : Ω → Prop) (O : Ω → Finset X)
  {a : Levels}

theorem witness_prob (h : RangeOK B N J) (hd : d ≤ 4)
    (hh : ∀ T, Sparse G B 2 T → p.prob (fun w => good w ∧ T ⊆ O w) ≤ a.p^T.card)
    (j : ℕ) (hj : j ≤ J) (u : Coord d) :
    p.prob (fun w => good w ∧ ¬ C.Clear B (O w) j u) ≤ intensity B a.p ^ (2^j) := by
  refine le_trans (p.prob_le_sum (C.witnesses B j u)
    (fun T w => good w ∧ T ⊆ O w) ?_) ?_
  · rintro w ⟨hg,he⟩
    unfold Clear at he
    push Not at he
    obtain ⟨T,ht,hu⟩ := he
    exact ⟨T,ht,hg,hu⟩
  refine le_trans (b := ∑ _ ∈ C.witnesses B j u, a.p ^ (6*2^j)) ?_ ?_
  · apply sum_le_sum
    intro U hu
    obtain ⟨_,hc,hs⟩ := C.witness_shape h hj hu
    exact (hh U hs).trans_eq (by rw [hc])
  rw [sum_const,nsmul_eq_mul,intensity,mul_pow,← pow_mul a.p]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg a.p_pos.le _)
  exact_mod_cast C.count_le B hd j u

theorem rare (h : RangeOK B N J) (hd : d ≤ 4) (hR : 1 ≤ R)
    (ha : intensity B a.p ≤ 1/2)
    (hh : ∀ T, Sparse G B 2 T → p.prob (fun w => good w ∧ T ⊆ O w) ≤ a.p^T.card)
    (x : X) : p.prob (fun w => good w ∧ C.irregular B J R (O w) x) ≤ risk B R a.p := by
  have wj (j : ℕ) (hj : j ∈ range (J+1)) :
      p.prob (fun w => good w ∧ ∃ u ∈ C.checkAt B R j x, ¬ C.Clear B (O w) j u) ≤
        (windowCount B * R^4) * intensity B a.p ^ (2^j) := by
    refine le_trans (p.prob_le_sum (C.checkAt B R j x)
      (fun u w => good w ∧ ¬ C.Clear B (O w) j u) ?_) ?_
    · rintro w ⟨hg,u,hu,he⟩; exact ⟨u,hu,hg,he⟩
    refine le_trans (sum_le_sum fun u _ => C.witness_prob p good O h hd hh j
      (Nat.le_of_lt_succ (mem_range.mp hj)) u) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (C.check_count hd hR _ _) (by unfold intensity; positivity)
  refine le_trans (p.prob_le_sum (range (J+1))
    (fun j w => good w ∧ ∃ u ∈ C.checkAt B R j x, ¬ C.Clear B (O w) j u) ?_)
    ((sum_le_sum wj).trans ?_)
  · rintro w ⟨hg,j,hj,he⟩; exact ⟨j,hj,hg,he⟩
  rw [← mul_sum,risk]
  exact mul_le_mul_of_nonneg_left (geom_sparse (by unfold intensity; positivity) ha _)
    (by unfold windowCount; positivity)

end Chart
end Toth34.Grid

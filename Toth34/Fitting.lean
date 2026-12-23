module

public import Toth34.Volume
public import Toth34.SumOsc
public import Mathlib.Data.Nat.Log

/-! Assembly of the spatial hypotheses. All parameters precede the volume limit. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

open Filter

variable {d N : ℕ} {X : Type} [DecidableEq X] [Fintype X] {G : Ground X} {B J k : ℕ} {a : Levels}

theorem room_large (a : Levels) : ∃ M : ℕ, ∀ J : ℕ, 2*M ≤ J → Room a J (J/2) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*multiplier a)
  obtain ⟨m,hm⟩ := exists_nat_gt (multiplier a ^ 2 * 5^4 / toler a)
  refine ⟨max a.m (max n m),?_⟩
  intro J hj
  have b : J/2 < 2^(J/2) := Nat.lt_two_pow_self
  refine ⟨by omega,by omega,by omega,hn.le.trans ?_,?_⟩
  · exact_mod_cast (show n ≤ 2^(J/2) by omega)
  rw [mul_comm (toler a),← div_le_iff₀ (toler_pos a)]
  exact hm.le.trans (by exact_mod_cast (show m ≤ 2^(J/2) by omega))

theorem scales (hb : 100000 ≤ B) (a : Levels) (R : ℕ) :
    ∀ᶠ L : ℕ in atTop, R ≤ L+3 ∧ ∃ J k, RangeOK B (L+3) J ∧ Room a J k := by
  obtain ⟨M,hM⟩ := room_large a
  refine eventually_atTop.mpr ⟨R + (B^(2*M))*1000,?_⟩
  intro L hL
  have bp : 1 < B := by omega
  have h : B^(2*M) ≤ (L+3)/1000 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have u : (L+3)/1000 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (pow_pos (by omega : 0 < B) _) h)
  let J := Nat.log B ((L+3)/1000)
  refine ⟨by omega,J,J/2,⟨hb,?_,?_⟩,hM J ((Nat.le_log_iff_pow_le bp u).mpr h)⟩
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide)).mp (Nat.pow_log_le_self B u)
  · have e : L+3 < B^(J+1)*1000 :=
      Nat.lt_mul_of_div_lt (Nat.lt_pow_succ_log_self bp _) (by decide)
    exact e.trans_eq (by ring)

structure Profile (B : ℕ) where
  a : Levels
  s : Horizon
  n : ℕ
  ample : Ample B
  radius : s.R = B^n
  power : budget B n ≤ s.β
  intensity_le : intensity B a.p ≤ 1/2
  risk_le : risk B s.R a.p ≤ s.ε
  small : s.error ≤ a.δ/8

namespace Chart
variable (C : Chart d N G) [Nonempty X]

omit [DecidableEq X] in
include C in
theorem collision (h : RangeOK B N J) (hd : 3 ≤ d) (hu : d ≤ 4)
    (r : Room a J k) {K : ℝ} (hp : 0 ≤ K) (hk : K ≤ capacity a J) :
    K^2 * pairFactor X d B k ≤ toler a := by
  have v := vol_pos X
  have u : 0 ≤ pairFactor X d B k := by unfold pairFactor; positivity
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hk _) u).trans (C.room_error h hd hu r)

include C in
theorem few (h : RangeOK B N J) (hd : 3 ≤ d) (hu : d ≤ 4) (r : Room a J k) :
    FewExceptions a (Sparse G B 2) :=
  (C.sample_fail h.pos a r.sample).trans
    ((C.collision h hd hu r (Nat.cast_nonneg _) (mult_bounds a J).2.1).trans (min_le_left _ _))

theorem fits (h : RangeOK B N J) (hd : 3 ≤ d) (hu : d ≤ 4)
    (P : Profile B) (r : Room P.a J k) (hr : P.s.R ≤ N) :
    (C.spatial h P.ample hd hu P.s P.radius hr P.power).Fits P.a := by
  have size := C.enough h hd r
  have v := vol_pos X
  have pR : 1 ≤ P.s.R := by rw [P.radius]; exact pow_pos h.pos _
  refine ⟨P.small,?_,C.few h hd hu r,?_,?_,?_⟩
  · intro T hT
    exact (mul_le_mul_of_nonneg_left (C.count_bound h hT (le_refl P.a.δ))
      (by norm_num : (0:ℝ) ≤ 2)).trans size
  · exact (mult_bounds P.a J).2.2.1.trans (by linarith)
  · intro Ω inst p event O hh x
    exact (C.rare p event O h hu pR P.intensity_le hh x).trans P.risk_le
  intro T hT ne ρ lo hi
  let K := Levels.count T.card ρ
  have pr : 0 < ρ := P.a.pos.trans_le lo
  have c : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have kt : (T.card:ℝ) ≤ K := by
    apply (le_div_iff₀ pr).mpr
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [P.a.lt]) c.le
  have kp := c.trans_le kt
  have kb := C.count_bound h hT lo
  have kv : K ≤ vol X := kb.trans (by linarith)
  have kw : 2*K ≤ 6*8^k :=
    (mul_le_mul_of_nonneg_left kb (by norm_num : (0:ℝ) ≤ 2)).trans r.wide
  have ke : K^2 * pairFactor X d B k ≤ P.a.δ/32 :=
    (C.collision h hd hu r kp.le kb).trans (min_le_right _ _)
  exact (C.fail_size h.pos T kp kv kt kw).trans (add_le_add le_rfl (by linarith only [ke]))

end Chart
end Toth34.Grid

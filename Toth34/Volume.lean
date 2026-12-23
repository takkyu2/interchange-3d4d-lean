module

public import Toth34.Scatter

/-! Volume estimates for every side length, including the incomplete last scale. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

variable {d N : ℕ} {X : Type} [DecidableEq X] [Fintype X] {G : Ground X} {B J k : ℕ}

def multiplier (a : Levels) : ℝ := (1024*24) / a.δ + a.N₀ + a.m

def capacity (a : Levels) (J : ℕ) : ℝ := multiplier a * 2^J

def toler (a : Levels) := min (a.δ^a.m / 2) (a.δ / 32)

theorem toler_pos (a : Levels) : 0 < toler a := by
  have := a.pos
  unfold toler; positivity

theorem mult_bounds (a : Levels) (J : ℕ) :
    0 < multiplier a ∧ a.m ≤ capacity a J ∧ a.N₀ ≤ capacity a J ∧
      1024*24 / a.δ ≤ multiplier a := by
  have ap := a.pos
  have bp := a.N_pos
  have c : 0 < multiplier a := by unfold multiplier; positivity
  have b : multiplier a ≤ capacity a J :=
    le_mul_of_one_le_right c.le (one_le_pow₀ (by norm_num))
  have : (0:ℝ) ≤ 1024*24 / a.δ := by positivity
  unfold multiplier at b ⊢
  exact ⟨c,by linarith,by linarith,by linarith⟩

structure Room (a : Levels) (J k : ℕ) : Prop where
  low : 2*k ≤ J
  high : J ≤ 2*k+1
  sample : a.m ≤ 6*2^k
  size : 2 * multiplier a ≤ 2^k
  error : (multiplier a)^2 * 5^4 ≤ toler a * 2^k

variable {a : Levels}

theorem Room.cap (h : Room a J k) : 2 * capacity a J ≤ (2:ℝ)^(k+J) := by
  rw [capacity,pow_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.size (by positivity)

theorem Room.wide (h : Room a J k) : 2 * capacity a J ≤ 6*8^k := by
  refine h.cap.trans ?_
  have e : k+J ≤ 3*k+1 := by have := h.high; omega
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) e).trans ?_
  rw [pow_succ,pow_mul]
  norm_num
  linarith [show (0:ℝ) < 8^k by positivity]

theorem RangeOK.pos (h : RangeOK B N J) : 0 < B := by have := h.base; omega
theorem RangeOK.large (h : RangeOK B N J) : B^J ≤ N := by have := h.low; omega
theorem RangeOK.side (h : RangeOK B N J) : 0 < N := lt_of_lt_of_le (pow_pos h.pos J) h.large

theorem RangeOK.diam (h : RangeOK B N J) : 2*N ≤ B^(J+2) := by
  have e := h.high
  rw [mul_assoc 1000,← pow_succ'] at e
  have : 100000*B^(J+1) ≤ B^(J+2) := scale_growth h.base (J+1)
  omega

theorem ball_scale (h : RangeOK B N J) (hk : 2*k ≤ J) (hu : d ≤ 4) :
    ((2*(2*B^k)+1:ℕ):ℝ)^d ≤ (5:ℝ)^4 * (B:ℝ)^(2*J) := by
  have a : (2*(2*B^k)+1)^d ≤ 5^4 * B^(2*J) := by
    have b : 0 < B^k := pow_pos h.pos k
    calc
      _ ≤ (5 * B^k)^d := Nat.pow_le_pow_left (by omega) _
      _ ≤ (5 * B^k)^4 := Nat.pow_le_pow_right (by positivity) hu
      _ = 5^4 * B^(k*4) := by rw [mul_pow,pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.pos (by omega))
  exact_mod_cast a

namespace Chart
variable (C : Chart d N G)

omit [DecidableEq X] in
include C in
theorem space (h : RangeOK B N J) (hd : 3 ≤ d) : (B:ℝ)^(3*J) ≤ vol X := by
  rw [C.vol_eq]
  have g : B^(3*J) ≤ N^d := by
    rw [mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left h.large 3).trans (Nat.pow_le_pow_right h.side hd)
  exact_mod_cast g

omit [DecidableEq X] in
include C in
theorem enough (h : RangeOK B N J) (hd : 3 ≤ d) (s : Room a J k) :
    2 * capacity a J ≤ vol X := by
  have g : k+J ≤ 3*J := by have := s.low; omega
  refine s.cap.trans (le_trans ?_ (C.space h hd))
  have t : 2^(k+J) ≤ B^(3*J) :=
    (Nat.pow_le_pow_left (by have := h.base; omega : 2 ≤ B) _).trans
      (Nat.pow_le_pow_right h.pos g)
  exact_mod_cast t

omit [DecidableEq X] in
include C in
theorem room_error (h : RangeOK B N J) (hd : 3 ≤ d) (hu : d ≤ 4) (s : Room a J k) :
    (capacity a J)^2 * pairFactor X d B k ≤ toler a := by
  have hp : 0 < (B:ℝ) := by exact_mod_cast h.pos
  have hv := C.space h hd
  have t := toler_pos a
  have b : (2:ℝ)^k * (2^J)^2 ≤ (B:ℝ)^J := by
    have g : 2^k * (2^J)^2 ≤ B^J := by
      have e : k ≤ J := by have := s.low; omega
      calc
        _ ≤ 2^J * (2^J)^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) e)
        _ = (2^J)^3 := by ring
        _ = 8^J := by rw [← pow_mul,mul_comm J,pow_mul]; norm_num
        _ ≤ _ := Nat.pow_le_pow_left (by have := h.base; omega) _
    exact_mod_cast g
  rw [pairFactor,← mul_div_assoc,div_le_iff₀ (lt_of_lt_of_le (pow_pos hp _) hv)]
  calc
    _ ≤ (capacity a J)^2 * (5^4 * (B:ℝ)^(2*J)) :=
      mul_le_mul_of_nonneg_left (ball_scale h s.low hu) (sq_nonneg _)
    _ = (multiplier a ^ 2 * 5^4) * ((2^J)^2 * (B:ℝ)^(2*J)) := by unfold capacity; ring
    _ ≤ toler a * 2^k * ((2^J)^2 * (B:ℝ)^(2*J)) :=
      mul_le_mul_of_nonneg_right s.error (by positivity)
    _ = toler a * (2^k * (2^J)^2) * (B:ℝ)^(2*J) := by ring
    _ ≤ toler a * (B:ℝ)^J * (B:ℝ)^(2*J) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b t.le) (by positivity)
    _ = toler a * (B:ℝ)^(3*J) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv t.le

variable [Nonempty X]

include C in
theorem test_size (h : RangeOK B N J) {T : Finset X} (ht : Sparse G B 2 T) :
    T.card ≤ 24*2^J := by
  let x : X := Classical.arbitrary X
  have e := ht x (J+2)
  have a : T ⊆ ball G x (B^(J+2)) := fun y _ =>
    mem_ball.mpr ((C.diameter x y).trans h.diam)
  rw [inter_eq_left.mpr a] at e
  exact e.trans_eq (by ring)

include C in
theorem count_bound (h : RangeOK B N J) {T : Finset X} (ht : Sparse G B 2 T)
    {ρ : ℝ} (hρ : a.δ ≤ ρ) : Levels.count T.card ρ ≤ capacity a J := by
  have u : (T.card:ℝ) ≤ 24*2^J := by exact_mod_cast C.test_size h ht
  unfold Levels.count
  calc
    1024 * T.card / ρ ≤ 1024*(24*2^J)/ρ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left u (by norm_num)) (a.pos.le.trans hρ)
    _ ≤ 1024*(24*2^J)/a.δ := div_le_div_of_nonneg_left (by positivity) a.pos hρ
    _ = 1024*24 / a.δ * 2^J := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mult_bounds a J).2.2.2 (by positivity)

end Chart
end Toth34.Grid

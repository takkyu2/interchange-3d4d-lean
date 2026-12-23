module

public import Toth34.Fitting

/-! A single fixed profile suffices for every longer time and all large volumes. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

variable {t : ℝ} {B k : ℕ}

theorem power_ge (h : 4096 ≤ t) {m : ℕ} (hm : 0 < m) : t ≤ t^m := by
  simpa using pow_le_pow_right₀ (by linarith : 1 ≤ t) (show 1 ≤ m from hm)

theorem choose_levels (h : 4096 ≤ t) :
    ∃ a : Levels, a.p = 1/t^100 ∧ a.δ = 1/t^104 := by
  have tp : 0 < t := by linarith
  have dp : 0 < 1/t^104 := by positivity
  have b : 4096 * (1/t^104) ≤ 1/t^100 := by
    have q := h.trans (power_ge h (by decide : 0 < 4))
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ t^100)).trans_eq (by ring)
  have p : 1/t^100 < 1 := (div_lt_one (by positivity)).mpr
    ((by linarith : 1 < t).trans_le (power_ge h (by decide)))
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (1/t^104)/16)
    (by norm_num : (1/2 : ℝ) < 1)
  have hm' : 2 * (1/2 : ℝ)^(m+1) < (1/t^104)/8 := by
    rw [pow_succ]; linarith
  exact ⟨⟨_,_,_,dp,b,p,Nat.succ_pos _,hm'⟩,rfl,rfl⟩

theorem total_error (h : 4096 ≤ t) :
    40*t^2/t^110 + 6*(1/t^110 + 1/t^110) ≤ (1/t^104)/8 := by
  have tp : 0 < t := by linarith
  have b : 1 ≤ t^2 := one_le_pow₀ (by linarith)
  have q : 416 ≤ t^4 := (by linarith : 416 ≤ t).trans (power_ge h (by decide))
  have c : 8*(40*t^2+12) ≤ t^6 := by
    refine le_trans (b := t^4*t^2) ?_ (by exact le_of_eq (by ring))
    linarith only [b,mul_le_mul_of_nonneg_right q (sq_nonneg t)]
  field_simp
  linarith only [c]

theorem intense (h : 4096 ≤ t) (hm : 2*(branching B : ℝ)^2 ≤ t) :
    intensity B (1/t^100) ≤ 1/2 := by
  have tp : 0 < t := by linarith
  have b := hm.trans (power_ge h (by decide : 0 < 600))
  unfold intensity
  rw [div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one]
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact b

theorem risk_small (h : 4096 ≤ t)
    (hw : windowCount B * (2*(branching B : ℝ)^2) ≤ t)
    {R : ℕ} (hr : (R:ℝ) = t^111) : risk B R (1/t^100) ≤ 1/t^110 := by
  have tp : 0 < t := by linarith
  have b := hw.trans (power_ge h (by decide : 0 < 46))
  rw [risk,intensity,hr,div_pow,one_pow]
  field_simp
  linarith only [b]

theorem pay (hb : 8^111 ≤ B) (ht : budget B 0 ≤ t) (e : t = (B:ℝ)^k) :
    budget B (111*k) ≤ t^2 := by
  have a : (8:ℝ)^(111*k) ≤ t := by
    rw [e,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) _
  calc
    _ = budget B 0 * 8^(111*k) := by
      unfold budget
      rw [pow_add (8:ℝ) (111*k) 2]
      norm_num
      ring
    _ ≤ t*t := mul_le_mul ht a (by positivity) (by rw [e]; positivity)
    _ = _ := (pow_two t).symm

theorem profile_exists : ∃ B : ℕ, 100000 ≤ B ∧ Nonempty (Profile B) := by
  obtain ⟨B,hb,hc,hd⟩ : ∃ B : ℕ, 100000 ≤ B ∧ Ample B ∧ 8^111 ≤ B := by
    refine ⟨max 100000 (max (81^4 * 320^2) (8^111)),le_max_left _ _,?_,?_⟩
    · exact (le_max_left _ _).trans (le_max_right _ _)
    exact (le_max_right _ _).trans (le_max_right _ _)
  let A := 2*(branching B : ℝ)^2
  obtain ⟨k,hk⟩ := exists_nat_gt (max (max (4096:ℝ) (budget B 0)) (max A (windowCount B * A)))
  let t := (B:ℝ)^k
  have g : (k:ℝ) ≤ t := by
    have b : k < B^k := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by omega) _)
    unfold t; exact_mod_cast b.le
  have h := hk.le.trans g
  rw [max_le_iff,max_le_iff,max_le_iff] at h
  have ht : 4096 ≤ t := h.1.1
  have tp : 0 < t := by linarith
  obtain ⟨a,pa,da⟩ := choose_levels ht
  let R := B^(111*k)
  have r : (R:ℝ) = t^111 := by
    unfold R t; rw [Nat.cast_pow,mul_comm 111,pow_mul]
  have l : 512*t^110 ≤ (R:ℝ) := by
    rw [r,pow_succ' t 110]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  let s : Horizon := ⟨t^110,R,t^2,1/t^110,by positivity,by positivity,by positivity,l⟩
  refine ⟨B,hb,⟨⟨a,s,111*k,hc,rfl,pay hd h.1.2 rfl,?_,?_,?_⟩⟩⟩
  · rw [pa]; exact intense ht h.2.1
  · rw [pa]; exact risk_small ht h.2.2 r
  rw [da]; exact total_error ht

end Toth34.Grid

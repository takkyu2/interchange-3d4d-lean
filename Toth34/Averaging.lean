module

public import Toth34.Shift

/-! The averaging gain at d ≥ 3 pays for a path of length 20B with room to spare. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

variable {ι : Type} {S : Finset ι} {K D E : ℝ}

def avg (S : Finset ι) (f : ι → ℝ) : ℝ := (∑ i ∈ S, f i) / S.card

theorem avg_unit {f : ι → ℝ} (hf : UnitVal f) : 0 ≤ avg S f ∧ avg S f ≤ 1 := by
  have a := sum_nonneg (s := S) fun i _ => (hf i).1
  have b := sum_le_card_nsmul S f 1 fun i _ => (hf i).2
  rw [nsmul_eq_mul,mul_one] at b
  exact ⟨div_nonneg a (by positivity),div_le_one_of_le₀ b (by positivity)⟩

theorem avg_bound (hs : S.Nonempty) {f : ι → ℝ} {v : ℝ}
    (he : ∀ i ∈ S, |v - f i| ≤ K) : |v - avg S f| ≤ K := by
  have hp : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have a := (abs_sum_le_sum_abs (fun i => v - f i) S).trans
    (sum_le_card_nsmul _ _ _ he)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_comm _ v,mul_comm _ K] at a
  rw [avg,← mul_div_cancel_right₀ v hp.ne',← sub_div,abs_div,abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr a

theorem avg_step (hs : S.Nonempty) {a b p : ι → ℝ} (hk : 0 ≤ K)
    (hd : 0 < D) (he : 0 ≤ E) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i ∈ S, |a i - b i| ≤ K*Real.sqrt (p i))
    (hu : ∑ i ∈ S, p i ≤ 81^4 * E) (hv : (81:ℝ)^4 * D^2 ≤ S.card) :
    |avg S a - avg S b| ≤ K * Real.sqrt E / D := by
  have hc : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have t : (∑ i ∈ S, (a i - b i))^2 ≤ S.card * ∑ i ∈ S, (a i - b i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => a i - b i)
  have c : ∑ i ∈ S, (a i - b i)^2 ≤ K^2 * (81^4 * E) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (sq_nonneg K))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have g := pow_le_pow_left₀ (abs_nonneg _) (h i hi) 2
    rwa [sq_abs,mul_pow,Real.sq_sqrt (hp _)] at g
  rw [avg,avg,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hc,div_le_div_iff₀ hc hd]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,mul_pow,mul_pow,Real.sq_sqrt he]
  calc
    _ ≤ (S.card * (K^2 * (81^4 * E))) * D^2 :=
      mul_le_mul_of_nonneg_right (t.trans (mul_le_mul_of_nonneg_left c hc.le)) (sq_nonneg _)
    _ = (K^2 * E * S.card) * (81^4 * D^2) := by ring
    _ ≤ (K^2 * E * S.card) * S.card := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by ring

variable {d B : ℕ}

def Ample (B : ℕ) := 81^4 * 320^2 ≤ B

theorem plenty (h : Ample B) (hd : 3 ≤ d) :
    (81:ℝ)^4 * (320*(B:ℝ))^2 ≤ (cube (0 : Coord d) B).card := by
  rw [cube_card]
  have b : 81^4 * (320*B)^2 ≤ (2*B+1)^d := calc
    _ = (81^4 * 320^2) * B^2 := by ring
    _ ≤ B * B^2 := Nat.mul_le_mul_right _ h
    _ = B^3 := by ring
    _ ≤ (2*B+1)^3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hd
  exact_mod_cast b

def coeff (j : ℕ) : ℝ := 256 * (1/16:ℝ)^j

theorem coeff_pos (j : ℕ) : 0 < coeff j := by unfold coeff; positivity

theorem gain (hu : d ≤ 4) (hb : 0 < B) (j : ℕ) (e : ℝ) :
    (d:ℝ) * ((5*B:ℕ) * (coeff j * Real.sqrt e / (320*B))) ≤ coeff (j+1) * Real.sqrt e := by
  have bp : 0 < (B:ℝ) := by exact_mod_cast hb
  have h := coeff_pos j
  refine le_trans (mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ 4 by exact_mod_cast hu)
    (by positivity)) ?_
  push_cast
  have : coeff (j+1) = coeff j / 16 := by unfold coeff; rw [pow_succ]; ring
  rw [this]
  field_simp
  ring_nf
  exact le_rfl

theorem nonempty_cube (u : Coord d) (B : ℕ) : (cube u B).Nonempty :=
  ⟨u,in_cube.mpr (Close.refl _ _)⟩

end Toth34.Grid

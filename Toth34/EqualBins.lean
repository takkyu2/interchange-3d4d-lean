module

public import Toth34.ClockMesh

/-! All Bernoulli slots have exactly the same law, including the last bin. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory Real Set Filter Topology
namespace Toth34.Slots

theorem bin_volume (n : ℕ) (j : Fin (n+1)) :
    volume.real (bin n ⁻¹' {j}) = 1 / ((n:ℝ)+1) := by
  let q := (n:ℝ)+1
  have hq : 0 < q := by unfold q; positivity
  have hn : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  have hj : (j.val:ℝ) ≤ n := Nat.cast_le.mpr hn
  let a : unitInterval := ⟨j.val/q,div_nonneg (by positivity) hq.le,
    (div_le_iff₀ hq).mpr (by unfold q; linarith)⟩
  let b : unitInterval := ⟨(j.val+1)/q,div_nonneg (by positivity) hq.le,
    (div_le_iff₀ hq).mpr (by unfold q; linarith)⟩
  have lower : Ico a b ⊆ bin n ⁻¹' {j} := by
    rintro t ⟨ht,hu⟩
    have g : ⌊q*(t:ℝ)⌋₊ = j.val := by
      rw [Nat.floor_eq_iff (mul_nonneg hq.le t.property.1),mul_comm]
      exact ⟨(div_le_iff₀ hq).mp ht,(lt_div_iff₀ hq).mp hu⟩
    exact Fin.ext (show min ⌊q*(t:ℝ)⌋₊ n = _ by rw [g,min_eq_left hn])
  have upper : bin n ⁻¹' {j} ⊆ Icc a b := by
    intro t ht
    have h : min ⌊q*(t:ℝ)⌋₊ n = j.val := congrArg Fin.val (show bin n t = j from ht)
    constructor
    · change (j.val:ℝ) / q ≤ (t:ℝ)
      rw [div_le_iff₀ hq,mul_comm]
      exact (Nat.cast_le.mpr (h ▸ min_le_left _ _ : j.val ≤ ⌊q*(t:ℝ)⌋₊)).trans
        (Nat.floor_le (mul_nonneg hq.le t.property.1))
    change (t:ℝ) ≤ ((j.val:ℝ)+1)/q
    rw [le_div_iff₀ hq,mul_comm]
    rcases hn.eq_or_lt with e|e
    · rw [e]
      exact mul_le_of_le_one_right hq.le t.property.2
    have v := show ⌊q*(t:ℝ)⌋₊ = j.val by omega
    exact le_of_lt (by rw [← v]; exact Nat.lt_floor_add_one _)
  have he : (b:ℝ) - (a:ℝ) = 1/q := by
    change ((j.val:ℝ)+1)/q - j.val/q = _
    ring
  rw [measureReal_def]
  have e : volume (bin n ⁻¹' {j}) = ENNReal.ofReal (1/q) := le_antisymm
    ((measure_mono upper).trans_eq (by rw [unitInterval.volume_Icc,he]))
    ((show ENNReal.ofReal (1/q) = volume (Ico a b) by rw [unitInterval.volume_Ico,he]).le.trans
      (measure_mono lower))
  rw [e,ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/q)]

def slots (s : ℝ) (n : ℕ) : ℕ := pieces s * (n+1)

def stepSize (s : ℝ) (n : ℕ) := s / slots s n
def chance (s : ℝ) (n : ℕ) := 1 - exp (-stepSize s n)

theorem equal_rate {s : ℝ} (hs : 0 < s) {d : ℕ} (F : Finset (Edge d)) (n : ℕ)
    (i : Gate s F (Fin (n+1))) :
    (prior s F (bin n) i).mass true = chance s n := by
  have h : (rate s : ℝ) = s / pieces s := Real.coe_toNNReal _ (div_nonneg hs.le (by positivity))
  simp only [prior,marginal,ite_true,void,bin_volume,h,chance,stepSize,slots,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  congr 2
  simp [div_eq_mul_inv,mul_assoc]
  exact Or.inl (mul_comm _ _)

end Toth34.Slots

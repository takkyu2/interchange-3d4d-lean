module

public import Toth34.Physical

/-! Choosing the mesh after time and volume have been fixed. -/

@[expose] public section
noncomputable section

open Classical Function Filter Topology Real
namespace Toth34

open Slots Torus Readers

namespace Slots

theorem slots_pos (s : ℝ) (n : ℕ) : 0 < slots s n := by unfold slots pieces; positivity

theorem limit_size (s : ℝ) : Tendsto (stepSize s) atTop (𝓝 0) := by
  have h : Tendsto (slots s) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ slots s n from
      le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left (n+1) (by unfold pieces; omega)))
      tendsto_id
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp h)

theorem chance_bounds {s : ℝ} (hs : 0 < s) (n : ℕ) (h : stepSize s n ≤ 1) :
    stepSize s n / 2 ≤ chance s n ∧ chance s n ≤ stepSize s n := by
  let t := stepSize s n
  have h₀ : 0 < t := div_pos hs (Nat.cast_pos.mpr (slots_pos s n))
  have h₁ : t ≤ 1 := h
  have b : exp (-t) ≤ 1 - t/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp t) (show 0 ≤ 1 - t/2 by linarith)]
  change t / 2 ≤ 1 - exp (-t) ∧ 1 - exp (-t) ≤ t
  constructor <;> linarith [add_one_le_exp (-t)]

theorem pace_exists {d : ℕ} (F : Finset (Edge d)) {s : ℝ} {X : Type} (G : Ground X)
    (H : Horizon) (a : Levels) (hs : 8*H.u ≤ s) :
    ∀ᶠ n in atTop, ∃ r : Pace G H (prior s F (bin n)),
      2*r.n ≤ slots s n ∧ 2*(G.edges.card*r.q) ≤ a.δ/16 := by
  have hu := H.up
  have ht : 0 < s := by linarith
  have hd := a.pos
  have small : ∀ᶠ n in atTop, 2*(G.edges.card * stepSize s n) ≤ a.δ/16 :=
    (((limit_size s).const_mul (G.edges.card:ℝ)).const_mul 2).eventually
      (ge_mem_nhds (by simpa using (by linarith : 0 < a.δ/16)))
  filter_upwards [(limit_size s).eventually (ge_mem_nhds hu),
    (limit_size s).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/128)),small] with n hn hq hf
  change stepSize s n ≤ H.u at hn
  change stepSize s n ≤ 1 / 128 at hq
  let t := stepSize s n
  let q := chance s n
  have hp : 0 < t := div_pos ht (Nat.cast_pos.mpr (slots_pos s n))
  obtain ⟨l,b⟩ := chance_bounds ht n (by linarith)
  have lt : 0 < q := (half_pos hp).trans_le l
  have bd : q ≤ H.u := b.trans hn
  have dd : 2*(G.edges.card*q) ≤ a.δ/16 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))
      (by norm_num : (0:ℝ) ≤ 2)).trans hf
  let m := ⌈H.u/q⌉₊
  have ml : H.u ≤ m*q := (div_le_iff₀ lt).mp (Nat.le_ceil _)
  have mu : m*q ≤ 2*H.u := by
    have e := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hu.le lt.le)).le lt.le
    rw [add_mul,one_mul,div_mul_cancel₀ _ lt.ne'] at e
    exact e.trans (by linarith)
  have large : s / 2 ≤ slots s n * q := by
    have h := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (slots s n))
    have e : slots s n * stepSize s n = s := mul_div_cancel₀ _ (Nat.cast_pos.mpr (slots_pos s n)).ne'
    dsimp [q]
    rw [← mul_div_assoc,e] at h
    exact h
  refine ⟨⟨q,m,lt,b.trans hq,by linarith [a.lt,a.δ_le],ml,mu,equal_rate ht F n⟩,?_,dd⟩
  have h : 2 * (m:ℝ) ≤ slots s n := by
    apply le_of_mul_le_mul_right _ lt
    linarith
  change 2*m ≤ slots s n
  exact_mod_cast h

end Slots

set_option synthInstance.maxSize 512

theorem physical_lower {d L : ℕ} (hd : 0 < d) {H : Horizon} {a : Levels}
    {G : Ground (Point d L)} (h : G.edges = net d L)
    {D : Spatial G H} (fit : D.Fits a) {s : ℝ} (hs : 8*H.u ≤ s) :
    (1/2) / a.N₀ ≤ pairProb d s L := by
  apply ge_of_tendsto (Torus.convergence d L s)
  filter_upwards [Slots.pace_exists (bonds d L) G H a hs] with n hn
  obtain ⟨r,time,small⟩ := hn
  rw [Torus.actual d L s n hd]
  exact r.pair fit (clock_windows d L s n hd h time) small

/-- Remaining spatial assertion. Both the threshold and the pin count are fixed
before taking a volume limit over all integer side lengths. -/
def TorusEstimates (d : ℕ) : Prop :=
  ∃ (H : Horizon) (a : Levels), ∀ᶠ L : ℕ in atTop,
    ∃ (G : Ground (Point d L)), G.edges = net d L ∧ ∃ D : Spatial G H, D.Fits a

theorem TorusEstimates.existence {d : ℕ} (h : TorusEstimates d)
    (hd : 0 < d) (h4 : d ≤ 4) : Existence d := by
  obtain ⟨H,a,good⟩ := h
  apply existence_of_uniform_pair_bound hd h4
  filter_upwards [eventually_ge_atTop (8*H.u)] with s hs
  refine ⟨_,div_pos (by norm_num : (0:ℝ) < 1/2) a.N_pos,?_⟩
  filter_upwards [good] with L hl
  obtain ⟨G,g,D,fit⟩ := hl
  exact physical_lower hd g fit hs

end Toth34

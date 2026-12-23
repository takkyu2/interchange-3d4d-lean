module

public import Toth34.Torus

/-! The infinite-volume bridge for the actual interchange field.
The same finite clock sample determines both sites in the pair observable. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory Filter Topology
namespace Toth34

open Torus

theorem pairMass_mem {X : Type} (V : Finset X) (π : X → X) :
    pairMass V π ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by unfold pairMass; positivity, ?_⟩
  by_cases h : V.card = 0
  · simp [pairMass,h]
  have hv : (0 : ℝ) < V.card := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [pairMass, div_le_iff₀ (by positivity), one_mul]
  calc
    _ ≤ ∑ _x ∈ V, (V.card : ℝ) := Finset.sum_le_sum fun x _ => by
      exact_mod_cast Finset.card_filter_le V (fun y => ∃ n : ℕ, π^[n] x = y)
    _ = _ := by simp [pow_two]

theorem pair_integrable (d L : ℕ) (s : ℝ) :
    Integrable (fun ω => pairMass (sites d L) (box s L ω)) (law d s) := by
  have h : Measurable (fun ω => pairMass (sites d L) (box s L ω)) :=
    fun U _ => measurable_event s L (fun π => pairMass (sites d L) π ∈ U)
  refine (integrable_const (1 : ℝ)).mono' h.aestronglyMeasurable <| ae_of_all _ fun ω => ?_
  have b := pairMass_mem (sites d L) (box s L ω)
  rw [Real.norm_eq_abs, abs_of_nonneg b.1]
  exact b.2

theorem pair_nonneg (d : ℕ) (s : ℝ) (L : ℕ) : 0 ≤ pairProb d s L :=
  integral_nonneg fun _ => (pairMass_mem _ _).1

theorem pair_le_one (d : ℕ) (s : ℝ) (L : ℕ) : pairProb d s L ≤ 1 := by
  have b := integral_mono (pair_integrable d L s) (integrable_const (1 : ℝ))
    (fun _ => (pairMass_mem _ _).2)
  simpa [pairProb] using b

theorem pair_cutoff (d : ℕ) (s : ℝ) (a L : ℕ) :
    pairProb d s L ≤ (a : ℝ) / (sites d L).card + torusTail d s a L := by
  obtain ⟨h,e⟩ := mass_expectation (dim := d) s L a
  have c := (integrable_const (μ := law d s) ((a : ℝ) / (sites d L).card))
  have b := integral_mono (pair_integrable d L s) (c.add h)
    (fun ω => pairMass_le_tail (sites d L) (box s L ω) a)
  simp only [Pi.add_apply] at b
  rw [integral_add c h,e] at b
  simpa [pairProb] using b

theorem sites_tendsto {d : ℕ} (hd : 0 < d) :
    Tendsto (fun L => ((sites d L).card : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  apply tendsto_atTop_mono _ tendsto_id
  intro L
  rw [(sizes d L).1]
  exact le_trans (Nat.le_add_right _ _) (Nat.le_pow hd)

theorem bridge {d : ℕ} (hd : 0 < d) (h4 : d ≤ 4) {s : ℝ} (hs : 0 < s) :
    liminf (pairProb d s) atTop ≤ theta d s := by
  apply liminf_le_of_le (isBoundedUnder_of_eventually_ge
    (Eventually.of_forall (pair_nonneg d s)))
  intro b hb
  apply ge_of_tendsto (cutoff_limit s)
  refine Eventually.of_forall fun a => ?_
  have h := ((sites_tendsto hd).const_div_atTop (a : ℝ)).add (volume_limit h4 s hs a)
  rw [zero_add] at h
  apply ge_of_tendsto h
  exact hb.mono fun L hL => hL.trans (pair_cutoff d s a L)

theorem existence_of_uniform_pair_bound {d : ℕ} (hd : 0 < d) (h4 : d ≤ 4)
    (h : ∀ᶠ s : ℝ in atTop, ∃ c : ℝ, 0 < c ∧ ∀ᶠ L in atTop, c ≤ pairProb d s L) :
    Existence d := by
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop 0))
  refine ⟨s₀,(hs₀ _ le_rfl).2,fun s hs => ?_⟩
  obtain ⟨⟨c,hc,hb⟩,hpos⟩ := hs₀ s hs
  have hup := isBoundedUnder_of_eventually_le
    (f := atTop) (u := pairProb d s) (Eventually.of_forall (pair_le_one d s))
  have hpos' := hc.trans_le (le_liminf_of_le hup.isCoboundedUnder_ge hb)
  exact ⟨construction h4 s hpos,limits h4 s hpos,hpos'.trans_le (bridge hd h4 hpos),hpos'⟩

end Toth34

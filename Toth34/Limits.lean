module

/- Adapted from Toth/Limits.lean in square-interchange-lean (Apache-2.0). -/

public import Toth34.Stabilization

/-! Full-volume convergence for each fixed cutoff, then the monotone cutoff limit. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth34

variable {dim : ℕ}

theorem tendsto_prob_of_stable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : ℕ → Set Ω} {F : Set Ω} (he : ∀ n, MeasurableSet (E n))
    (hf : MeasurableSet F) (h : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ E n ↔ ω ∈ F) :
    Tendsto (fun n => μ.real (E n)) atTop (𝓝 (μ.real F)) := by
  let f := fun n => (E n).indicator (1 : Ω → ℝ)
  have conv : Tendsto (fun n => ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, F.indicator 1 ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n =>
      (measurable_one.indicator (he n)).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun n => ae_of_all _ fun ω => by
        simp only [f, indicator_apply, Pi.one_apply]
        split <;> simp
    · filter_upwards [h] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω] with n hn
      simp only [f, indicator_apply, hn]
  simpa only [f, integral_indicator_one hf, integral_indicator_one (he _)] using conv

theorem volume_limit (hD : dim ≤ 4) (s : ℝ) (hs : 0 < s) (a : ℕ) :
    Tendsto (torusTail dim s a) atTop (𝓝 (latticeTail dim s a)) := by
  refine tendsto_prob_of_stable (μ := law dim s)
    (fun L => measurable_long (measurable_box s L) 0 a)
    (measurable_long (measurable_lattice s) 0 a) ?_
  filter_upwards [(construction hD s hs).2.2] with ω h
  have eq : ∀ᶠ L in atTop, ∀ i ∈ Finset.range a,
      (box s L ω)^[i+1] 0 = (lattice s ω)^[i+1] 0 :=
    (eventually_all_finset _).mpr fun i _ => h.2 0 (i+1)
  filter_upwards [eq] with L hl
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [hl i (Finset.mem_range.mpr hi)]

theorem infinite_eq (s : ℝ) (x : (Site dim)) :
    {ω | InfiniteAt (lattice s ω) x} = ⋂ a, {ω | Long (lattice s ω) x a} := by
  ext ω
  simp only [mem_ofPred_eq, mem_iInter, Long, InfiniteAt]
  exact ⟨fun h _ i _ => h i, fun h i => h (i+1) i (Nat.lt_succ_self i)⟩

theorem cutoff_limit (s : ℝ) :
    Tendsto (latticeTail dim s) atTop (𝓝 (theta dim s)) := by
  let E := fun a => {ω : Sample dim | Long (lattice s ω) 0 a}
  have anti : Antitone E := fun _ _ h _ hu i hi => hu i (lt_of_lt_of_le hi h)
  have t := tendsto_measure_iInter_atTop (μ := law dim s) (s := E)
    (fun a => (measurable_long (measurable_lattice s) 0 a).nullMeasurableSet)
    anti ⟨0, measure_ne_top _ _⟩
  rw [theta, measureReal_def, infinite_eq]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp t

theorem limits (hD : dim ≤ 4) (s : ℝ) (hs : 0 < s) : Limits dim s :=
  ⟨volume_limit hD s hs, cutoff_limit s⟩

end Toth34

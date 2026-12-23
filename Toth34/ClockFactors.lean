module

/- Adapted from Toth/ClockFactors.lean in square-interchange-lean (Apache-2.0). -/

public import Toth34.ClockTimes
public import Mathlib.Probability.Independence.Integration

/-! The complete clock array separates into independent counts and independent continuous marks. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth34

variable {dim : ℕ}

namespace Slots

def zip {I A B : Type*} (z : (I → A) × (I → B)) (i : I) := (z.1 i,z.2 i)

theorem measure_zip {I A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (zip (I := I)) ((Measure.infinitePi fun _ => μ).prod
      (Measure.infinitePi fun _ => ν)) (Measure.infinitePi fun _ => μ.prod ν) := by
  have mz : Measurable (zip (I := I) (A := A) (B := B)) :=
    .of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨mz,Measure.eq_infinitePi _ ?_⟩
  intro F U hu
  have hm := ((measurableSet_pi (Finset.countable_toSet F)).mpr (.inl (fun i _ => hu i)))
  rw [Measure.map_apply mz hm,Measure.prod_apply (hm.preimage mz)]
  let f : I → A → ℝ≥0∞ := fun i x => ν (Prod.mk x ⁻¹' U i)
  have mf (i : I) : Measurable (f i) := measurable_measure_prodMk_left (hu i)
  have eq (x : I → A) :
      (Measure.infinitePi fun _ : I => ν) (Prod.mk x ⁻¹' (zip ⁻¹' (F : Set I).pi U)) =
      ∏ i ∈ F, f i (x i) := by
    have h : Prod.mk x ⁻¹' (zip ⁻¹' (F : Set I).pi U) =
        (F : Set I).pi (fun i => Prod.mk (x i) ⁻¹' U i) := by ext y; simp [Set.mem_pi,zip]
    rw [h,Measure.infinitePi_pi _ (fun i _ => (hu i).preimage measurable_prodMk_left)]
  simp_rw [eq]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun F (fun i (x : I → A) => f i (x i))
    (iIndepFun_infinitePi mf) (fun i => (mf i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [Measure.prod_apply (hu i)]
  exact (measurePreserving_eval_infinitePi (fun _ : I => μ) i).lintegral_comp (mf i)

abbrev countsLaw (dim : ℕ) (s : ℝ) := Measure.infinitePi fun _ : (Edge dim) => poissonMeasure (rate s)
abbrev marksLaw (dim : ℕ) := Measure.infinitePi fun _ : (Tick dim) => (volume : Measure unitInterval)

def assemble (z : ((Edge dim) → ℕ) × ((Tick dim) → unitInterval)) (e : (Edge dim)) : Clock :=
  (z.1 e, fun j => z.2 (e,j))

theorem measure_assemble (s : ℝ) :
    MeasurePreserving assemble ((countsLaw dim s).prod (marksLaw dim)) (layerLaw dim s) := by
  let ν := Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)
  let e := MeasurableEquiv.curry (Edge dim) ℕ unitInterval
  have h : MeasurePreserving e (marksLaw dim) (Measure.infinitePi fun _ : (Edge dim) => ν) :=
    ⟨e.measurable,Measure.infinitePi_map_curry (fun _ _ => volume)⟩
  exact (measure_zip (poissonMeasure (rate s)) ν).comp ((MeasurePreserving.id _).prod h)

def relabel (p : Equiv.Perm (Tick dim)) (u : (Tick dim) → unitInterval) (t : (Tick dim)) := u (p t)

theorem measure_relabel (p : Equiv.Perm (Tick dim)) : MeasurePreserving (relabel p) (marksLaw dim) (marksLaw dim) := by
  have h : relabel p = MeasurableEquiv.piCongrLeft (fun _ => unitInterval) p.symm := by
    funext u t
    obtain ⟨x,rfl⟩ := p.symm.surjective t
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp [relabel]
  rw [h]
  exact ⟨MeasurableEquiv.measurable _,Measure.infinitePi_map_piCongrLeft (fun _ => volume) _⟩

end Slots
end Toth34

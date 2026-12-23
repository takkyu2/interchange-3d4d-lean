module

/- Adapted from Toth/PoissonInputs.lean in square-interchange-lean (Apache-2.0). -/

public import Toth34.PoissonVoid

/-! Joint law of the finite circuit inputs taken from the full clock space. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth34

variable {dim : ℕ}

set_option synthInstance.maxSize 512

namespace Slots

theorem finite_eval {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Finset I) (E : ↥F → Set Ω) (h : ∀ i, MeasurableSet (E i)) :
    (Measure.infinitePi fun _ : I => μ).real {x | ∀ i : F, x i ∈ E i} =
      ∏ i : F, μ.real (E i) := by
  let D (i : I) := if hi : i ∈ F then E ⟨i,hi⟩ else ∅
  have hm (i : I) (hi : i ∈ F) : MeasurableSet (D i) := by
    simpa [D,hi] using h ⟨i,hi⟩
  have hs : {x : I → Ω | ∀ i : F, x i ∈ E i} = (↑F : Set I).pi D := by
    ext x
    simp only [Set.mem_pi,Finset.mem_coe,mem_ofPred_eq,Subtype.forall]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [show D i = E ⟨i,hi⟩ by simp [D,hi]]
  rw [hs,measureReal_def,Measure.infinitePi_pi _ hm,ENNReal.toReal_prod,
    ← Finset.prod_coe_sort F (fun i => (μ (D i)).toReal)]
  exact Finset.prod_congr rfl fun i _ => by simp [D,i.property,measureReal_def]

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {cut : unitInterval → J}

abbrev Gate (s : ℝ) (F : Finset (Edge dim)) (J : Type*) :=
  ↥(Finset.range (pieces s)) × ↥F × J

def input (s : ℝ) (F : Finset (Edge dim)) (cut : unitInterval → J) (ω : (Sample dim))
    (i : Gate s F J) : Bool := bits cut (ω i.1 i.2.1) i.2.2

def prior (s : ℝ) (F : Finset (Edge dim)) (cut : unitInterval → J) (i : Gate s F J) :=
  marginal s cut i.2.2

omit [Fintype J] in
theorem measurable_input (s : ℝ) (F : Finset (Edge dim)) (hc : Measurable cut) :
    Measurable (input s F cut) := by
  refine Measurable.of_eval fun i => ?_
  exact (measurable_pi_apply i.2.2).comp ((measurable_bits hc).comp
    ((measurable_pi_apply i.2.1.val).comp (measurable_pi_apply i.1.val)))

theorem input_prob (s : ℝ) (F : Finset (Edge dim)) (hc : Measurable cut) (b : Gate s F J → Bool) :
    (law dim s).real {ω | input s F cut ω = b} = ∏ i, (prior s F cut i).mass (b i) := by
  let D (i : ↥(Finset.range (pieces s))) (e : F) := {c | bits cut c = fun j => b (i,e,j)}
  let E (i : ↥(Finset.range (pieces s))) := {l : (Layer dim) | ∀ e : F, l e ∈ D i e}
  have hd (i e) : MeasurableSet (D i e) :=
    (measurable_bits hc) (measurableSet_singleton _)
  have he (i) : MeasurableSet (E i) :=
    (Measurable.forall fun e : F => measurableSet_setOfPred.mp
      ((hd i e).preimage (measurable_pi_apply e.val))).setOf
  have eq : {ω | input s F cut ω = b} =
      {ω : (Sample dim) | ∀ i : ↥(Finset.range (pieces s)), ω i ∈ E i} := by
    ext ω
    exact ⟨fun h i e => funext fun j => congrFun h (i,e,j),
      fun h => funext fun ⟨i,e,j⟩ => congrFun (h i e) j⟩
  rw [eq,law,finite_eval _ _ E he,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [layerLaw,finite_eval _ _ (D i) (hd i),Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun e _ => bits_prob s hc (fun j => b (i,e,j))

theorem input_integral [DecidableEq J] (s : ℝ) (F : Finset (Edge dim)) (hc : Measurable cut)
    (Y : (Gate s F J → Bool) → ℝ) :
    (∫ ω, Y (input s F cut ω) ∂law dim s) = (Readers.joint (prior s F cut)).E Y := by
  have hm := measurable_input s F hc
  have hi : Integrable Y ((law dim s).map (input s F cut)) := Integrable.of_finite
  rw [← integral_map hm.aemeasurable hi.aestronglyMeasurable,integral_fintype hi]
  apply Finset.sum_congr rfl
  intro b _
  rw [smul_eq_mul,measureReal_def,Measure.map_apply hm (measurableSet_singleton _),
    ← measureReal_def]
  exact congrArg (· * Y b) (input_prob s F hc b)

end Slots
end Toth34

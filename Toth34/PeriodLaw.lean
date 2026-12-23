module

/- Adapted from Toth/PeriodLaw.lean in square-interchange-lean (Apache-2.0). -/

public import Toth34.ClockTimes
public import Toth34.Stabilization

/-! Independent checks on the clock intensity and the period used by the specification. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Toth34

variable {dim : ℕ}
namespace Period

def seriesLaw (s : ℝ) := Measure.infinitePi fun _ : ℕ => clockLaw s

instance (s : ℝ) : IsProbabilityMeasure (seriesLaw s) := by
  unfold seriesLaw
  infer_instance

theorem by_edge (s : ℝ) :
    MeasurePreserving (fun ω : (Sample dim) => fun e i => ω i e) (law dim s)
      (Measure.infinitePi fun _ : (Edge dim) => seriesLaw s) := by
  let u := MeasurableEquiv.curry ℕ (Edge dim) Clock
  let v := MeasurableEquiv.curry (Edge dim) ℕ Clock
  let p := Equiv.prodComm ℕ (Edge dim)
  let r := MeasurableEquiv.piCongrLeft (fun _ : (Edge dim) × ℕ => Clock) p
  have a : MeasurePreserving u.symm (law dim s) (Measure.infinitePi fun _ : ℕ × (Edge dim) => clockLaw s) :=
    ⟨u.symm.measurable,Measure.infinitePi_map_curry_symm (fun _ _ => clockLaw s)⟩
  have b : MeasurePreserving r (Measure.infinitePi fun _ : ℕ × (Edge dim) => clockLaw s)
      (Measure.infinitePi fun _ : (Edge dim) × ℕ => clockLaw s) :=
    ⟨r.measurable,Measure.infinitePi_map_piCongrLeft (fun _ => clockLaw s) p⟩
  have c : MeasurePreserving v (Measure.infinitePi fun _ : (Edge dim) × ℕ => clockLaw s)
      (Measure.infinitePi fun _ : (Edge dim) => seriesLaw s) :=
    ⟨v.measurable,Measure.infinitePi_map_curry (fun _ _ => clockLaw s)⟩
  convert c.comp (b.comp a) using 1
  funext ω e i
  exact (Equiv.piCongrLeft_apply_apply (fun _ : (Edge dim) × ℕ => Clock) p (u.symm ω) (i,e)).symm

def count (i : ℕ) (u : ℕ → Clock) := (u i).1

theorem counts (s : ℝ) (n : ℕ) :
    HasLaw (∑ i ∈ Finset.range (n+1), count i)
      (poissonMeasure ((n+1 : ℕ) * rate s)) (seriesLaw s) := by
  have m : ∀ i, Measurable (count i) := fun i => measurable_fst.comp (measurable_pi_apply i)
  have l (i : ℕ) : HasLaw (count i) (poissonMeasure (rate s)) (seriesLaw s) := by
    have p : MeasurePreserving Prod.fst (clockLaw s) (poissonMeasure (rate s)) :=
      ⟨measurable_fst,by simp [clockLaw,Measure.map_fst_prod]⟩
    exact (p.comp (measurePreserving_eval_infinitePi (fun _ : ℕ => clockLaw s) i)).hasLaw
  have ind : iIndepFun count (seriesLaw s) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => clockLaw s)
      (X := fun _ => (@Prod.fst ℕ (ℕ → unitInterval))) (fun _ => measurable_fst)
  induction n with
  | zero => simpa using l 0
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    exact (ind.indepFun_sum_range_succ m _).hasLaw_add_poissonMeasure ih (l _)

theorem full_count (s : ℝ) (hs : 0 < s) :
    HasLaw (∑ i ∈ Finset.range (pieces s), count i) (poissonMeasure s.toNNReal) (seriesLaw s) := by
  have t : (pieces s:ℝ≥0)*rate s = s.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul,NNReal.coe_natCast,rate_eq s hs,Real.coe_toNNReal _ hs.le]
    exact mul_div_cancel₀ _ (by unfold pieces; positivity)
  rw [← t]
  exact counts s _

/-- Over the entire period, the field of ring counts has product Poisson law of mean s. -/
theorem all_counts (s : ℝ) (hs : 0 < s) :
    MeasurePreserving (fun ω : (Sample dim) => fun e => ∑ i ∈ Finset.range (pieces s), (ω i e).1)
      (law dim s) (Measure.infinitePi fun _ : (Edge dim) => poissonMeasure s.toNNReal) := by
  let f := ∑ i ∈ Finset.range (pieces s), count i
  have m : Measurable f := by
    rw [show f = fun u => ∑ i ∈ Finset.range (pieces s), count i u by
      funext u; simp [f,Finset.sum_apply]]
    exact Finset.measurable_sum _ (fun i _ => measurable_fst.comp (measurable_pi_apply i))
  have h : MeasurePreserving (fun x : (Edge dim) → ℕ → Clock => fun e => f (x e))
      (Measure.infinitePi fun _ : (Edge dim) => seriesLaw s)
      (Measure.infinitePi fun _ : (Edge dim) => poissonMeasure s.toNNReal) := by
    refine ⟨Measurable.of_eval fun e => m.comp (measurable_pi_apply e),?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ => m)]
    exact congrArg Measure.infinitePi (funext fun _ => (full_count s hs).map_eq)
  convert h.comp (by_edge s) using 1
  funext ω e
  simp [f,Finset.sum_apply,count]

end Period
end Toth34

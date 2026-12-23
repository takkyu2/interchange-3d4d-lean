module

/- Adapted from Toth/PeriodWords.lean in square-interchange-lean (Apache-2.0). -/

public import Toth34.Labels
public import Toth34.PeriodLaw

/-! The chronologically ordered edge list for a complete period, on any finite bond set. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Toth34

variable {dim : ℕ}
namespace Period

open Slots

/-- Read the first n time intervals, forgetting the within-edge serial numbers. -/
def ordered (F : Finset (Edge dim)) (n : ℕ) (ω : (Sample dim)) :=
  (List.range n).flatMap (fun i => edgeWord F (ω i))

theorem ordered_support (F : Finset (Edge dim)) (n : ℕ) (ω : (Sample dim)) :
    ∀ e ∈ ordered F n ω, e ∈ F := by
  intro e h
  obtain ⟨i,_,a⟩ := List.mem_flatMap.mp h
  obtain ⟨u,t,rfl⟩ := List.mem_map.mp a
  exact (mem_word.mp t).1

theorem ordered_succ (F : Finset (Edge dim)) (n : ℕ) (ω : (Sample dim)) :
    ordered F (n+1) ω = ordered F n ω ++ edgeWord F (ω n) := by
  simp [ordered,List.range_succ]

def prefixEvent (n : ℕ) (u : List (Edge dim)) :=
  {w : ↥(Finset.range n) → List (Edge dim) |
    ((List.range n).flatMap fun i => if h : i ∈ Finset.range n then w ⟨i,h⟩ else []) = u}

theorem ordered_event (F : Finset (Edge dim)) (n : ℕ) (u : List (Edge dim)) :
    {ω | ordered F n ω = u} =
    (fun (ω : (Sample dim)) (i : ↥(Finset.range n)) => edgeWord F (ω i)) ⁻¹' prefixEvent n u := by
  ext ω
  simp only [prefixEvent,mem_preimage,mem_ofPred_eq,ordered]
  apply iff_of_eq
  congr 1
  apply List.flatMap_congr
  intro i hi
  rw [dite_eq_left (by simpa using hi)]

theorem measurable_ordered (F : Finset (Edge dim)) (n : ℕ) (u : List (Edge dim)) :
    MeasurableSet {ω | ordered F n ω = u} := by
  let _ : MeasurableSpace (List (Edge dim)) := ⊤
  let _ : MeasurableSingletonClass (List (Edge dim)) := ⟨fun _ => trivial⟩
  have m : Measurable (edgeWord F) := measurable_to_countable' fun t =>
    (measurable_edgeWord_eq F t).setOf
  rw [ordered_event]
  exact (Set.to_countable _).measurableSet.preimage (Measurable.of_eval fun i =>
    m.comp (measurable_pi_apply i.val))

theorem joint (s : ℝ) (F : Finset (Edge dim)) (n : ℕ) (u v : List (Edge dim)) :
    (law dim s).real ({ω | ordered F n ω = u} ∩ {ω | edgeWord F (ω n) = v}) =
    (law dim s).real {ω | ordered F n ω = u} * (layerLaw dim s).real {c | edgeWord F c = v} := by
  let _ : MeasurableSpace (List (Edge dim)) := ⊤
  let _ : MeasurableSingletonClass (List (Edge dim)) := ⟨fun _ => trivial⟩
  have m : Measurable (edgeWord F) := measurable_to_countable' fun t =>
    (measurable_edgeWord_eq F t).setOf
  have hp : iIndepFun (fun i : ℕ => fun ω : (Sample dim) => edgeWord F (ω i)) (law dim s) :=
    iIndepFun_infinitePi (P := fun _ => layerLaw dim s) (X := fun _ => edgeWord F) (fun _ => m)
  have he := hp.indepFun_finset (Finset.range n) {n}
    (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self)
    (fun i => m.comp (measurable_pi_apply i))
  let V := {w : ↥({n} : Finset ℕ) → List (Edge dim) | w ⟨n,by simp⟩ = v}
  have t := he.measure_inter_preimage_eq_mul (prefixEvent n u) V (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet
  have k := (measurePreserving_eval_infinitePi (fun _ : ℕ => layerLaw dim s) n).measureReal_preimage
    (measurable_edgeWord_eq F v).setOf.nullMeasurableSet
  rw [ordered_event,← k]
  exact (congrArg ENNReal.toReal t).trans ENNReal.toReal_mul

/-- The binomial convolution of the two word probabilities. -/
theorem add_weight (r t : ℝ) (m k : ℕ) :
    (∑ i ∈ Finset.range (k+1), weight r m i * weight t m (k-i)) =
      weight (r+t) m k := by
  unfold weight
  rw [neg_add,Real.exp_add,mul_pow,add_pow,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : (k.choose i:ℝ) * i.factorial * (k-i).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (show i ≤ k from Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  field_simp
  rw [← h]
  ring

theorem ordered_law (s : ℝ) (F : Finset (Edge dim)) (n : ℕ) (w : List (Edge dim))
    (hw : ∀ e ∈ w, e ∈ F) :
    (law dim s).real {ω | ordered F n ω = w} = weight (n * (rate s:ℝ)) F.card w.length := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => simp [ordered,weight]
    | cons a w => simp [ordered,weight]
  | succ n ih =>
    let E (i : ℕ) := {ω | ordered F n ω = w.take i} ∩ {ω | edgeWord F (ω n) = w.drop i}
    have cut : {ω | ordered F (n+1) ω = w} = ⋃ i ∈ Finset.range (w.length+1), E i := by
      ext ω
      simp only [mem_ofPred_eq,mem_iUnion,Finset.mem_range,ordered_succ,E,mem_inter_iff]
      constructor
      · rintro rfl
        exact ⟨(ordered F n ω).length,by rw [List.length_append]; omega,
          List.take_left.symm,List.drop_left.symm⟩
      rintro ⟨i,_,a,b⟩
      rw [a,b,List.take_append_drop]
    have d : (↑(Finset.range (w.length+1)) : Set ℕ).PairwiseDisjoint E := by
      intro i hi j hj h
      refine Set.disjoint_left.mpr fun ω a b => h ?_
      have eq := congrArg List.length (a.1.symm.trans b.1)
      rwa [List.length_take_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
        List.length_take_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))] at eq
    have m (i : ℕ) (_ : i ∈ Finset.range (w.length+1)) : MeasurableSet (E i) :=
      (measurable_ordered ..).inter <|
        (measurable_edgeWord_eq F _).setOf.preimage (measurable_pi_apply n)
    rw [cut,measureReal_biUnion_finset d m,Nat.cast_succ,add_mul,one_mul,← add_weight]
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold E
    rw [joint,ih _ (fun e h => hw e (List.mem_of_mem_take h)),
      edgeWord_prob s _ _ (fun e h => hw e (List.mem_of_mem_drop h)),
      List.length_take_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),List.length_drop]

/-- One whole period has the word law at parameter s, independently of the subdivision. -/
theorem full_law (s : ℝ) (hs : 0 < s) (F : Finset (Edge dim)) (w : List (Edge dim))
    (hw : ∀ e ∈ w, e ∈ F) :
    (law dim s).real {ω | ordered F (pieces s) ω = w} =
    Real.exp (-(F.card:ℝ)*s) * s^w.length / w.length.factorial := by
  rw [ordered_law s F _ w hw,rate_eq s hs,mul_div_cancel₀ _ (by unfold pieces; positivity)]
  rw [weight,← Real.exp_nat_mul,neg_mul,mul_neg]

/-- Apply the list of transpositions from left to right. -/
def transact (f : (Edge dim) → (Site dim)) (w : List (Edge dim)) (x : (Site dim)) :=
  w.foldl (fun y e => Equiv.swap e.1 (f e) y) x

theorem transact_word (f : (Edge dim) → (Site dim)) (F : Finset (Edge dim)) (c : (Layer dim)) (x : (Site dim)) :
    transact f (edgeWord F c) x = run f (word F c) x := by
  simp [transact,edgeWord,List.foldl_map,run]

theorem torus_action (s : ℝ) (L : ℕ) (ω : (Sample dim)) (x : (Site dim)) :
    box s L ω x = transact (endpoint L) (ordered (bonds dim L) (pieces s) ω) x := by
  unfold box ordered
  generalize List.range (pieces s) = is
  induction is using List.reverseRecOn with
  | nil => rfl
  | append_singleton is i ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [ih]
    unfold transact
    rw [List.foldl_append]
    exact (transact_word _ _ _ _).symm

end Period
end Toth34

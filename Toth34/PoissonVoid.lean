module

/- Adapted from Toth/PoissonVoid.lean in square-interchange-lean (Apache-2.0). -/

public import Toth34.Measurability
public import Toth34.ReaderLaw

/-! The exact Poisson void functional and independence of the occupancy bits. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth34

open Real

def silent (D : Set unitInterval) : Set Clock :=
  {c | ∀ i < c.1, c.2 i ∉ D}

theorem measurable_silent {D : Set unitInterval} (hd : MeasurableSet D) :
    MeasurableSet (silent D) :=
  (Measurable.forall fun i =>
    (measurableSet_setOfPred.mp (measurableSet_lt measurable_const measurable_fst)).imp
      (measurableSet_setOfPred.mp (hd.preimage ((measurable_pi_apply i).comp measurable_snd)).compl)).setOf

theorem silent_mass (s : ℝ) {D : Set unitInterval} (hd : MeasurableSet D) :
    (clockLaw s).real (silent D) = exp (-(rate s : ℝ) * volume.real D) := by
  let E (n : ℕ) : Set Clock :=
    {n} ×ˢ (↑(Finset.range n) : Set ℕ).pi (fun _ => Dᶜ)
  have eq : silent D = ⋃ n, E n := by
    ext ⟨n,w⟩
    simp [silent,E,Set.mem_pi]
  have hm (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_singleton n).prod ((measurableSet_pi (Finset.countable_toSet _)).mpr
      (.inl fun _ _ => hd.compl))
  have hp : Pairwise (Function.onFun Disjoint E) := by
    intro m n hmn
    exact disjoint_left.mpr fun x h k => hmn ((show x.1 = m from h.1).symm.trans k.1)
  have hreal : (clockLaw s).real (silent D) = ∑' n, (clockLaw s).real (E n) := by
    simp only [measureReal_def,eq,measure_iUnion hp hm,
      ENNReal.tsum_toReal_eq (fun n => measure_ne_top (clockLaw s) (E n))]
  rw [hreal]
  have em (n : ℕ) : (clockLaw s).real (E n) = exp (-(rate s : ℝ)) *
      (((rate s : ℝ) * (1 - volume.real D))^n / n.factorial) := by
    unfold E clockLaw
    rw [measureReal_prod_prod,poissonMeasure_real_singleton,measureReal_def,
      Measure.infinitePi_pi _ (fun _ _ => hd.compl), Finset.prod_const,Finset.card_range,
      ENNReal.toReal_pow, ← measureReal_def,measureReal_compl hd,probReal_univ,mul_pow]
    ring
  simp_rw [em]
  rw [tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp _).tsum_eq,← Real.exp_eq_exp_ℝ,
    ← Real.exp_add]
  congr 1
  ring

namespace Slots

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {cut : unitInterval → J}

def bits (cut : unitInterval → J) (c : Clock) (j : J) : Bool :=
  if c ∈ silent (cut ⁻¹' {j}) then false else true

def void (s : ℝ) (cut : unitInterval → J) (j : J) : ℝ :=
  exp (-(rate s : ℝ) * volume.real (cut ⁻¹' {j}))

def marginal (s : ℝ) (cut : unitInterval → J) (j : J) : Readers.Law Bool where
  mass b := if b then 1 - void s cut j else void s cut j
  nonneg b := by
    have hn : 0 ≤ void s cut j := (exp_pos _).le
    have hu : void s cut j ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (NNReal.coe_nonneg _)) measureReal_nonneg)
    cases b
    · exact hn
    exact sub_nonneg.mpr hu
  norm := by simp

omit [Fintype J] in
theorem measurable_bits (hc : Measurable cut) : Measurable (bits cut) := by
  apply Measurable.of_eval
  intro j
  exact Measurable.ite (measurable_silent (hc (measurableSet_singleton j)))
    measurable_const measurable_const

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem bits_false (c : Clock) (j : J) :
    bits cut c j = false ↔ ∀ i < c.1, cut (c.2 i) ≠ j := by
  simp [bits,silent]

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem bits_true (c : Clock) (j : J) :
    bits cut c j = true ↔ ∃ i < c.1, cut (c.2 i) = j := by
  simp [← Bool.not_eq_false,bits_false]

theorem empty_prob (s : ℝ) (hc : Measurable cut) (Z : Finset J) :
    (clockLaw s).real {c | ∀ j ∈ Z, bits cut c j = false} = ∏ j ∈ Z, void s cut j := by
  let E (j : J) := cut ⁻¹' {j}
  have hm (j : J) : MeasurableSet (E j) := hc (measurableSet_singleton _)
  have he : {c | ∀ j ∈ Z, bits cut c j = false} = silent (⋃ j ∈ Z, E j) := by
    ext c
    simp only [mem_ofPred_eq,bits_false,silent,mem_iUnion,not_exists]
    exact ⟨fun h i hi j hj => h j hj i hi, fun h j hj i hi => h i hi j hj⟩
  have hu : MeasurableSet (⋃ j ∈ Z, E j) := MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hm j
  rw [he,silent_mass s hu,
    measureReal_biUnion_finset (s := Z) (pairwiseDisjoint_fiber cut _) (fun j _ => hm j),
    Finset.mul_sum,Real.exp_sum]
  rfl

def pattern (cut : unitInterval → J) (Z T : Finset J) : Set Clock :=
  {c | (∀ j ∈ Z, bits cut c j = false) ∧ ∀ j ∈ T, bits cut c j = true}

theorem measurable_pattern (hc : Measurable cut) (Z T : Finset J) :
    MeasurableSet (pattern cut Z T) := by
  have hb (j : J) : Measurable (fun c => bits cut c j) :=
    (measurable_pi_apply j).comp (measurable_bits hc)
  exact (Measurable.and
    (Measurable.forall fun j => measurable_const.imp ((hb j).eq measurable_const))
    (Measurable.forall fun j => measurable_const.imp ((hb j).eq measurable_const))).setOf

theorem pattern_prob (s : ℝ) (hc : Measurable cut) (Z T : Finset J)
    (dis : Disjoint Z T) :
    (clockLaw s).real (pattern cut Z T) =
      (∏ j ∈ Z, void s cut j) * ∏ j ∈ T, (1 - void s cut j) := by
  induction T using Finset.induction_on generalizing Z with
  | empty => simpa [pattern] using empty_prob s hc Z
  | @insert i T hi ih =>
    have hn : i ∉ Z := fun hz => Finset.disjoint_left.mp dis hz (Finset.mem_insert_self _ _)
    have hzt : Disjoint Z T := dis.mono_right (Finset.subset_insert _ _)
    have hzit : Disjoint (insert i Z) T := Finset.disjoint_insert_left.mpr ⟨hi,hzt⟩
    have eq : pattern cut Z (insert i T) =
        pattern cut Z T \ pattern cut (insert i Z) T := by
      ext c
      cases h : bits cut c i <;> simp [pattern,h]
    have sub : pattern cut (insert i Z) T ⊆ pattern cut Z T := fun c h =>
      ⟨fun j hj => h.1 j (Finset.mem_insert_of_mem hj),h.2⟩
    rw [eq,measureReal_sdiff sub (measurable_pattern hc _ _), ih Z hzt, ih _ hzit,
      Finset.prod_insert hn,Finset.prod_insert hi]
    ring

theorem bits_prob (s : ℝ) (hc : Measurable cut) (b : J → Bool) :
    (clockLaw s).real {c | bits cut c = b} = ∏ j, (marginal s cut j).mass (b j) := by
  let Z := Finset.univ.filter fun j => b j = false
  let T := Finset.univ.filter fun j => ¬ b j = false
  have hd : Disjoint Z T := Finset.disjoint_left.mpr fun _ hz ht =>
    (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hz).2
  have eq : {c | bits cut c = b} = pattern cut Z T := by
    ext c
    constructor
    · intro he
      change bits cut c = b at he
      exact ⟨fun j hj => he ▸ (Finset.mem_filter.mp hj).2, fun j hj =>
        (congrFun he j).trans (by simpa using (Finset.mem_filter.mp hj).2)⟩
    rintro ⟨hz,ht⟩
    funext j
    cases h : b j
    · exact hz j (by simp [Z,h])
    exact ht j (by simp [T,h])
  rw [eq,pattern_prob s hc _ _ hd,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => b j = false)
      (fun j => (marginal s cut j).mass (b j))]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun j hj => by simp [marginal,(Finset.mem_filter.mp hj).2])
    (Finset.prod_congr rfl fun j hj => by
      have ht : b j = true := by simpa using (Finset.mem_filter.mp hj).2
      simp [marginal,ht])


end Slots
end Toth34

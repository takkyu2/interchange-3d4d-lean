module

/- Adapted from Toth/ClockMesh.lean in square-interchange-lean (Apache-2.0). -/

public import Toth34.ClockTimes

/-! Recover the complete ordered word from independent Boolean clock slots in the limit. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth34

variable {dim : ℕ}

set_option synthInstance.maxSize 512

namespace Slots

abbrev Code (dim n : ℕ) := Fin (n+1) ×ₗ Lex (Site dim) ×ₗ Fin dim

def encode {n : ℕ} (e : (Edge dim)) (j : Fin (n+1)) : Code dim n :=
  toLex (j,toLex (toLex e.1,e.2))

def decode {n : ℕ} (a : Code dim n) : (Edge dim) :=
  let e := ofLex (ofLex a).2
  (ofLex e.1,e.2)

def record (s : ℝ) (F : Finset (Edge dim)) (ω : (Sample dim)) (i : ↥(Finset.range (pieces s))) : List (Edge dim) :=
  (word F (ω i)).map Prod.fst

def meshSet (s : ℝ) (F : Finset (Edge dim)) (n : ℕ) (b : Gate s F (Fin (n+1)) → Bool)
    (i : ↥(Finset.range (pieces s))) : Finset (Code dim n) :=
  (Finset.univ.filter (fun p : ↥F × Fin (n+1) => b (i,p)))
    |>.image fun p => encode p.1.val p.2

def approx (s : ℝ) (F : Finset (Edge dim)) (n : ℕ) (b : Gate s F (Fin (n+1)) → Bool)
    (i : ↥(Finset.range (pieces s))) : List (Edge dim) :=
  ((meshSet s F n b i).sort (· ≤ ·)).map decode

def stamp (c : (Layer dim)) (n : ℕ) (t : (Tick dim)) : Code dim n :=
  encode t.1 (bin n (time c t))

theorem meshSet_eq (s : ℝ) (F : Finset (Edge dim)) (n : ℕ) (ω : (Sample dim)) (i : ↥(Finset.range (pieces s))) :
    meshSet s F n (input s F (bin n) ω) i = ((word F (ω i)).map (stamp (ω i) n)).toFinset := by
  ext a
  simp only [meshSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,input,
    bits_true,List.mem_toFinset,List.mem_map,mem_word]
  constructor
  · rintro ⟨⟨e,b⟩,⟨u,hu,he⟩,rfl⟩
    exact ⟨(e.val,u),⟨e.property,hu⟩,by exact congrArg (encode e.val) he⟩
  rintro ⟨⟨e,u⟩,⟨he,hu⟩,rfl⟩
  exact ⟨(⟨e,he⟩,_),⟨u,hu,rfl⟩,rfl⟩

theorem stamp_sorted (F : Finset (Edge dim)) (c : (Layer dim)) (h : Function.Injective (time c)) :
    ∀ᶠ n in atTop, ((word F c).map (stamp c n)).Pairwise (· < ·) := by
  filter_upwards [separate c F] with n hn
  apply List.pairwise_map.mpr
  apply ((pairwise_word F c).and (List.nodup_iff_pairwise_ne.mp (nodup_word F c))).imp_of_mem
  intro t u ht hu he
  have hl : time c t < time c u := by
    have ha : key c t ≤ key c u := he.1
    exact (Prod.Lex.le_iff.mp ha).resolve_right fun hc => he.2 (h hc.1)
  apply Prod.Lex.lt_iff.mpr
  exact .inl (hn t (mem_ticks.mpr (mem_word.mp ht)) u (mem_ticks.mpr (mem_word.mp hu)) hl)

theorem eventual_record (s : ℝ) (F : Finset (Edge dim)) :
    ∀ᵐ ω ∂law dim s, ∀ᶠ n in atTop, approx s F n (input s F (bin n) ω) = record s F ω := by
  have h : ∀ᵐ ω ∂law dim s, ∀ i, Function.Injective (time (ω i)) := ae_all_iff.mpr fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => layerLaw dim s) i).quasiMeasurePreserving.ae (no_ties s)
  filter_upwards [h] with ω hω
  have he : ∀ᶠ n in atTop, ∀ i : ↥(Finset.range (pieces s)),
      ((word F (ω i)).map (stamp (ω i) n)).Pairwise (· < ·) :=
    eventually_all.mpr fun i => stamp_sorted F _ (hω i)
  filter_upwards [he] with n hn
  funext i
  rw [approx,meshSet_eq,(List.toFinset_sort _ (hn i).nodup).mpr
      ((hn i).imp fun ht => le_of_lt ht),List.map_map]
  rfl

abbrev Words (dim : ℕ) (s : ℝ) := ↥(Finset.range (pieces s)) → List (Edge dim)

theorem record_single (s : ℝ) (F : Finset (Edge dim)) (i : ↥(Finset.range (pieces s))) (w : List (Edge dim)) :
    MeasurableSet {ω | record s F ω i = w} := by
  have he : {ω | record s F ω i = w} =
      ⋃ v : List (Tick dim), ⋃ (_ : v.map Prod.fst = w), {ω : (Sample dim) | word F (ω i) = v} := by
    ext ω
    simp [record]
  rw [he]
  exact MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ =>
    (measurable_word_eq F v).setOf.preimage (measurable_pi_apply i.val)

theorem record_fiber (s : ℝ) (F : Finset (Edge dim)) (w : Words dim s) :
    MeasurableSet {ω | record s F ω = w} := by
  simp_rw [funext_iff]
  exact (Measurable.forall fun i => measurableSet_setOfPred.mp (record_single s F i (w i))).setOf

theorem measurable_record (s : ℝ) (F : Finset (Edge dim)) (Y : Words dim s → ℝ) :
    Measurable (fun ω => Y (record s F ω)) := by
  intro D _
  have eq : (fun ω => Y (record s F ω)) ⁻¹' D =
      ⋃ w : Words dim s, ⋃ (_ : Y w ∈ D), {ω | record s F ω = w} := by
    ext ω
    simp
  rw [eq]
  exact MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun _ => record_fiber s F w

/-- The expectation in a finite product of Bernoulli inputs. -/
def trial (s : ℝ) (F : Finset (Edge dim)) (n : ℕ) (Y : Words dim s → ℝ) :=
  (Readers.joint (prior s F (bin n))).E fun b => Y (approx s F n b)

theorem trial_formula (s : ℝ) (F : Finset (Edge dim)) (n : ℕ) (Y : Words dim s → ℝ) :
    trial s F n Y = ∫ ω, Y (approx s F n (input s F (bin n) ω)) ∂law dim s :=
  (input_integral s F (measurable_bin n) (fun b => Y (approx s F n b))).symm

theorem trial_measurable (s : ℝ) (F : Finset (Edge dim)) (n : ℕ) (Y : Words dim s → ℝ) :
    Measurable (fun ω => Y (approx s F n (input s F (bin n) ω))) :=
  (Measurable.of_discrete (f := fun b => Y (approx s F n b))).comp
    (measurable_input s F (measurable_bin n))

theorem trial_limit (s : ℝ) (F : Finset (Edge dim)) (Y : Words dim s → ℝ)
    {Z : (Sample dim) → ℝ} (hz : Integrable Z (law dim s))
    (hb : ∀ n, ∀ᵐ ω ∂law dim s, |Y (approx s F n (input s F (bin n) ω))| ≤ Z ω) :
    Tendsto (fun n => trial s F n Y) atTop (𝓝 (∫ ω, Y (record s F ω) ∂law dim s)) := by
  simp_rw [trial_formula]
  refine tendsto_integral_of_dominated_convergence Z
    (fun n => (trial_measurable s F n Y).aestronglyMeasurable) hz
    (fun n => by simpa only [Real.norm_eq_abs] using hb n) ?_
  filter_upwards [eventual_record s F] with ω h
  exact tendsto_const_nhds.congr' (h.mono fun n he => congrArg Y he.symm)

theorem bounded_trial_limit (s : ℝ) (F : Finset (Edge dim)) (Y : Words dim s → ℝ)
    {C : ℝ} (hb : ∀ w, |Y w| ≤ C) :
    Tendsto (fun n => trial s F n Y) atTop (𝓝 (∫ ω, Y (record s F ω) ∂law dim s)) :=
  trial_limit s F Y (integrable_const C) (fun _ => ae_of_all _ fun _ => hb _)

end Slots
end Toth34

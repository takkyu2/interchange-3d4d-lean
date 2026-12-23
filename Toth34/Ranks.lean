module

/- Adapted from Toth/Ranks.lean in square-interchange-lean (Apache-2.0). -/

public import Toth34.ClockFactors
public import Mathlib.Data.List.Permutation

/-! Uniform ranks conditional on the observed Poisson multiplicities, including the empty word. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth34

variable {dim : ℕ}

namespace Slots

theorem extend_perm {A : Type*} {a b : List A} (hp : a.Perm b) (nd : a.Nodup) :
    ∃ p : Equiv.Perm A, a.map p = b ∧ ∀ x ∉ a, p x = x := by
  induction hp with
  | nil => exact ⟨Equiv.refl A,rfl,fun _ _ => rfl⟩
  | cons x _ ih =>
    obtain ⟨hx,ha⟩ := List.nodup_cons.mp nd
    obtain ⟨p,e,h⟩ := ih ha
    exact ⟨p,by rw [List.map_cons,h x hx,e],fun y hy => h y fun t => hy (List.mem_cons_of_mem _ t)⟩
  | swap x y l =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    refine ⟨Equiv.swap x y,?_,?_⟩
    · have eq : l.map (Equiv.swap x y) = l.map id :=
        List.map_congr_left fun z hz => Equiv.swap_apply_of_ne_of_ne
          (fun h => nd.2.1 (h ▸ hz)) (fun h => nd.1.2 (h ▸ hz))
      simp [eq]
    intro z hz
    simp only [List.mem_cons,not_or] at hz
    exact Equiv.swap_apply_of_ne_of_ne hz.2.1 hz.1
  | trans hab _ ih i =>
    obtain ⟨p,e,h⟩ := ih nd
    obtain ⟨q,d,k⟩ := i (nd.perm hab)
    refine ⟨p.trans q,by rw [← e] at d; simpa using d,fun x hx => ?_⟩
    rw [Equiv.trans_apply,h x hx,k x (mt hab.mem_iff.mpr hx)]


theorem strict_order {c : (Layer dim)} (hc : Function.Injective (time c)) {w : List (Tick dim)}
    (hn : w.Nodup) :
    w.Pairwise (tickOrder c).le ↔ w.Pairwise (fun t u => time c t < time c u) := by
  constructor
  · intro h
    apply (h.and hn).imp
    rintro t u ⟨le,ne⟩
    change key c t ≤ key c u at le
    rw [Prod.Lex.le_iff] at le
    exact le.resolve_right fun e => ne (hc e.1)
  intro h
  exact h.imp fun _ => Prod.Lex.le_iff.mpr (.inl ‹_›)

theorem perm_prob (s : ℝ) (F : Finset (Edge dim)) {a b : List (Tick dim)} (hp : a.Perm b) (nd : a.Nodup) :
    (layerLaw dim s).real {c | word F c = a} = (layerLaw dim s).real {c | word F c = b} := by
  obtain ⟨p,hp',-⟩ := extend_perm hp nd
  let A := Prod.map (id : ((Edge dim) → ℕ) → _) (relabel p)
  have ma := measure_assemble (dim := dim) s
  have mb : MeasurePreserving (assemble ∘ A) ((countsLaw dim s).prod (marksLaw dim)) (layerLaw dim s) :=
    ma.comp ((MeasurePreserving.id _).prod (measure_relabel p))
  rw [← mb.measureReal_preimage ((measurable_word_eq F a).setOf.nullMeasurableSet),
    ← ma.measureReal_preimage ((measurable_word_eq F b).setOf.nullMeasurableSet)]
  apply measureReal_congr
  filter_upwards [ma.quasiMeasurePreserving.ae (no_ties s),
    mb.quasiMeasurePreserving.ae (no_ties s)] with z h₁ h₂
  change word F (assemble (A z)) = a ↔ word F (assemble z) = b
  rw [word_iff,word_iff,strict_order h₁ (nd.perm hp),strict_order h₂ nd]
  simp only [nd,nd.perm hp,true_and,hp.mem_iff]
  have eq : b.Pairwise (fun t u => time (assemble z) t < time (assemble z) u) ↔
      a.Pairwise (fun t u => time (assemble (A z)) t < time (assemble (A z)) u) := by
    rw [← hp',List.pairwise_map]
    rfl
  rw [eq]
  rfl


def spells (F : Finset (Edge dim)) (n : (Edge dim) → ℕ) (a : List (Tick dim)) : Prop :=
  a.Nodup ∧ ∀ t, t ∈ a ↔ t.1 ∈ F ∧ t.2 < n t.1

theorem counts_prob (s : ℝ) (F : Finset (Edge dim)) (n : (Edge dim) → ℕ) :
    (layerLaw dim s).real {c | ∀ e ∈ F, (c e).1 = n e} =
    ∏ e ∈ F, (poissonMeasure (rate s)).real {n e} := by
  let E : (Edge dim) → Set Clock := fun e => {n e} ×ˢ univ
  have eq : {c : (Layer dim) | ∀ e ∈ F, (c e).1 = n e} = (F : Set (Edge dim)).pi E := by
    ext c
    simp [Set.mem_pi,E]
  rw [eq,measureReal_def,layerLaw,Measure.infinitePi_pi _
    (fun e _ => (measurableSet_singleton _).prod .univ),ENNReal.toReal_prod]
  simp [clockLaw,measureReal_def]

theorem spelled_iff (F : Finset (Edge dim)) (n : (Edge dim) → ℕ) (c : (Layer dim)) {a : List (Tick dim)}
    (ha : spells F n a) : (word F c).Perm a ↔ ∀ e ∈ F, (c e).1 = n e := by
  rw [List.perm_ext_iff_of_nodup (nodup_word F c) ha.1]
  simp_rw [mem_word,ha.2]
  constructor
  · intro h e he
    have q (j : ℕ) : j < (c e).1 ↔ j < n e := by simpa [he] using h (e,j)
    have := q (c e).1
    have := q (n e)
    omega
  intro h t
  by_cases ht : t.1 ∈ F <;> simp [ht,h]

theorem word_prob (s : ℝ) (F : Finset (Edge dim)) (n : (Edge dim) → ℕ) {a : List (Tick dim)}
    (ha : spells F n a) :
    (layerLaw dim s).real {c | word F c = a} =
      (∏ e ∈ F, (poissonMeasure (rate s)).real {n e}) / a.length.factorial := by
  let P := a.permutations.toFinset
  let E := fun b : List (Tick dim) => {c | word F c = b}
  have eq : {c : (Layer dim) | ∀ e ∈ F, (c e).1 = n e} = ⋃ b ∈ P, E b := by
    ext c
    simp only [P,E,mem_ofPred_eq,mem_iUnion,List.mem_toFinset,List.mem_permutations]
    rw [← spelled_iff F n c ha]
    simp
  have H : (P : Set (List (Tick dim))).PairwiseDisjoint E :=
    pairwiseDisjoint_fiber (word F) _
  have he (b : List (Tick dim)) (hb : b ∈ P) : (layerLaw dim s).real (E b) =
      (layerLaw dim s).real (E a) := by
    have h := List.perm_of_mem_permutations (List.mem_toFinset.mp hb)
    exact perm_prob s F h (ha.1.perm h.symm)
  have hc : P.card = a.length.factorial := by
    unfold P
    rw [List.toFinset_card_of_nodup (List.nodup_permutations _ ha.1),
      List.length_permutations]
  rw [← counts_prob,eq,measureReal_biUnion_finset H
    (fun b _ => (measurable_word_eq F b).setOf),Finset.sum_congr rfl he,
    Finset.sum_const,hc,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

end Slots
end Toth34

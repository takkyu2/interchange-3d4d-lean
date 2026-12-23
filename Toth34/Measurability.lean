module

/- Adapted from Toth/Measurability.lean in square-interchange-lean (Apache-2.0). -/

public import Toth34.Model

/-! Measurability, including the stabilization event and its complement. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth34

variable {dim : ℕ}

instance probClock (s : ℝ) : IsProbabilityMeasure (clockLaw s) := by
  unfold clockLaw
  infer_instance

instance probLayer (s : ℝ) : IsProbabilityMeasure (layerLaw dim s) := by
  unfold layerLaw
  infer_instance

instance probLaw (s : ℝ) : IsProbabilityMeasure (law dim s) := by
  unfold law
  infer_instance

@[simp] theorem mem_ticks {t : (Tick dim)} {F : Finset (Edge dim)} {c : (Layer dim)} :
    t ∈ ticks F c ↔ t.1 ∈ F ∧ t.2 < (c t.1).1 := by
  rcases t with ⟨e, i⟩
  simp [ticks, Prod.mk.injEq]

@[simp] theorem mem_word {t : (Tick dim)} {F : Finset (Edge dim)} {c : (Layer dim)} :
    t ∈ word F c ↔ t.1 ∈ F ∧ t.2 < (c t.1).1 := by
  unfold word
  rw [Finset.mem_sort, mem_ticks]

theorem nodup_word (F : Finset (Edge dim)) (c : (Layer dim)) : (word F c).Nodup := by
  unfold word
  exact Finset.sort_nodup _ _

theorem pairwise_word (F : Finset (Edge dim)) (c : (Layer dim)) :
    (word F c).Pairwise (tickOrder c).le := by
  unfold word
  exact Finset.pairwise_sort _ _

theorem word_iff {F : Finset (Edge dim)} {c : (Layer dim)} {w : List (Tick dim)} :
    word F c = w ↔ w.Nodup ∧ (∀ t : (Tick dim), t ∈ w ↔ t.1 ∈ F ∧ t.2 < (c t.1).1) ∧
      w.Pairwise (tickOrder c).le := by
  constructor
  · rintro rfl
    exact ⟨nodup_word _ _, fun _ => mem_word, pairwise_word _ _⟩
  · rintro ⟨nd, h, hw⟩
    let _ : LinearOrder (Tick dim) := tickOrder c
    have eh : ticks F c = w.toFinset := by ext t; simp only [mem_ticks, List.mem_toFinset, h]
    unfold word
    rw [eh]
    exact (List.toFinset_sort (tickOrder c).le nd).mpr hw

theorem measurable_order (t u : (Tick dim)) : Measurable fun c => (tickOrder c).le t u := by
  change Measurable fun c => key c t ≤ key c u
  simp only [Prod.Lex.le_iff, key, ofLex_toLex]
  have time (v : (Tick dim)) : Measurable fun c : (Layer dim) => (c v.1).2 v.2 := by fun_prop
  exact (measurableSet_setOfPred.mp (measurableSet_lt (time t) (time u))).or
    (((time t).eq (time u)).and measurable_const)

theorem measurable_sorted (w : List (Tick dim)) :
    Measurable fun c => w.Pairwise (tickOrder c).le := by
  induction w with
  | nil => simp
  | cons t w ih =>
    simp only [List.pairwise_cons]
    exact (Measurable.forall fun u => measurable_const.imp (measurable_order t u)).and ih

theorem measurable_word_eq (F : Finset (Edge dim)) (w : List (Tick dim)) :
    Measurable fun c => word F c = w := by
  simp only [word_iff]
  refine measurable_const.and ((Measurable.forall fun t => measurable_const.iff
    (measurable_const.and ?_)).and (measurable_sorted w))
  exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const
    (measurable_pi_apply t.1).fst)

theorem measurable_run (F : Finset (Edge dim)) (f : (Edge dim) → (Site dim)) (x : (Site dim)) :
    Measurable fun c => run f (word F c) x := by
  apply measurable_to_countable'
  intro y
  change MeasurableSet {c | run f (word F c) x = y}
  have h (c : (Layer dim)) : run f (word F c) x = y ↔
      ∃ w : List (Tick dim), word F c = w ∧ run f w x = y := by simp
  simp_rw [h]
  exact (Measurable.exists fun w => (measurable_word_eq F w).and measurable_const).setOf

theorem measurable_apply_site {Ω : Type*} [MeasurableSpace Ω] {g : Ω → (Site dim) → (Site dim)}
    (hg : ∀ x, Measurable fun ω => g ω x) {f : Ω → (Site dim)} (hf : Measurable f) :
    Measurable fun ω => g ω (f ω) := by
  have h : Measurable (fun p : Ω × (Site dim) => g p.1 p.2) :=
    measurable_from_prod_countable_left hg
  exact h.comp (measurable_id.prodMk hf)

theorem measurable_box (s : ℝ) (L : ℕ) (x : (Site dim)) :
    Measurable fun ω : Sample dim => box s L ω x := by
  unfold box
  generalize List.range (pieces s) = is
  induction is using List.reverseRecOn with
  | nil => exact measurable_const
  | append_singleton is i ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine measurable_apply_site
      (g := fun ω : (Sample dim) => run (endpoint L) (word (bonds dim L) (ω i))) ?_ ih
    intro y
    exact (measurable_run (bonds dim L) (endpoint L) y).comp (measurable_pi_apply i)

theorem eq_lattice_of_eventually {s : ℝ} {ω : (Sample dim)} {x y : (Site dim)}
    (h : ∀ᶠ L in atTop, box s L ω x = y) : lattice s ω x = y := by
  have h' : ∃ z, ∀ᶠ L in atTop, box s L ω x = z := ⟨y, h⟩
  rw [lattice, dite_eq_left h']
  obtain ⟨L, hl, hl'⟩ := (h'.choose_spec.and h).exists
  exact hl.symm.trans hl'

theorem measurable_lattice (s : ℝ) (x : (Site dim)) : Measurable fun ω => lattice s ω x := by
  let P := fun y ω => ∀ᶠ L in atTop, box s L ω x = y
  have mp (y : (Site dim)) : Measurable (P y) := by
    simp only [P, eventually_atTop]
    exact Measurable.exists fun n => Measurable.forall fun L =>
      measurable_const.imp ((measurable_box s L x).eq_const _)
  have char (y : (Site dim)) (ω : (Sample dim)) : lattice s ω x = y ↔
      P y ω ∨ (¬ ∃ z, P z ω) ∧ x = y := by
    by_cases h : ∃ z, P z ω
    · obtain ⟨z, hz⟩ := h
      constructor
      · intro e
        have : z = y := (eq_lattice_of_eventually hz).symm.trans e
        exact .inl (this ▸ hz)
      · rintro (hp | ⟨hn, _⟩)
        · exact eq_lattice_of_eventually hp
        · exact (hn ⟨z, hz⟩).elim
    · rw [lattice, dite_eq_right h]
      simp [h, show ¬ P y ω from fun e => h ⟨y, e⟩]
  apply measurable_to_countable'
  intro y
  change MeasurableSet {ω | lattice s ω x = y}
  simp_rw [char]
  exact ((mp y).or ((Measurable.exists mp).not.and measurable_const)).setOf

theorem measurable_iterate {Ω : Type*} [MeasurableSpace Ω] {π : Ω → (Site dim) → (Site dim)}
    (hp : ∀ x, Measurable fun ω => π ω x) (x : (Site dim)) (n : ℕ) :
    Measurable fun ω => (π ω)^[n] x := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact measurable_apply_site hp ih

theorem measurable_long {Ω : Type*} [MeasurableSpace Ω] {π : Ω → (Site dim) → (Site dim)}
    (hp : ∀ x, Measurable fun ω => π ω x) (x : (Site dim)) (a : ℕ) :
    MeasurableSet {ω | Long (π ω) x a} :=
  (Measurable.forall fun i => measurable_const.imp
    ((measurable_iterate hp x (i+1)).eq_const x).not).setOf

theorem measurable_infinite (s : ℝ) (x : (Site dim)) :
    MeasurableSet {ω | InfiniteAt (lattice s ω) x} :=
  (Measurable.forall fun i =>
    ((measurable_iterate (measurable_lattice s) x (i+1)).eq_const x).not).setOf

end Toth34

module

/- Adapted from Toth/Locality.lean in square-interchange-lean (Apache-2.0). -/

public import Toth34.Measurability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Finite exploration during one period, for arbitrary fixed positive s. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth34

variable {dim : ℕ}

abbrev Dir (dim : ℕ) := Bool × Fin dim

def step (b : Fin dim) : Site dim := fun i => if i = b then 1 else 0

def tip (e : (Edge dim)) : (Site dim) := e.1 + step e.2

def leg (x : (Site dim)) (d : (Dir dim)) : (Edge dim) :=
  (if d.1 then x else x - step d.2, d.2)

def move (x : (Site dim)) (d : (Dir dim)) : (Site dim) :=
  if d.1 then x + step d.2 else x - step d.2

def span (x y : Site dim) : ℕ := Finset.univ.sup fun i => (x i - y i).natAbs

theorem span_move (x y : Site dim) (d : Dir dim) :
    span x y ≤ span (move x d) y + 1 := by
  apply Finset.sup_le
  intro i _
  have hi : (move x d i - y i).natAbs ≤ span (move x d) y :=
    Finset.le_sup (f := fun i => (move x d i - y i).natAbs) (Finset.mem_univ i)
  rcases d with ⟨_ | _, b⟩ <;> simp only [move, Bool.false_eq_true, ↓reduceIte,
    Pi.add_apply, Pi.sub_apply, step] at hi ⊢ <;> split_ifs at hi <;> omega

/-- Vertices in U are already accounted for by an earlier step. -/
def Trapped (c : (Layer dim)) (U : Set (Site dim)) (x : (Site dim)) (n : ℕ) : Prop :=
  ∃ S : Set (Site dim), x ∈ S ∧ (∀ y ∈ S, span x y ≤ n) ∧
    ∀ y ∈ S, y ∉ U → ∀ d, 0 < (c (leg y d)).1 → move y d ∈ U ∨ move y d ∈ S

theorem escape_step {c : (Layer dim)} {U : Set (Site dim)} {x : (Site dim)} {n : ℕ}
    (h : ¬Trapped c U x (n+1)) :
    ∃ d, x ∉ U ∧ move x d ∉ U ∧ 0 < (c (leg x d)).1 ∧
      ¬Trapped c (insert x U) (move x d) n := by
  by_contra! no
  apply h
  let P := fun (d : (Dir dim)) (S : Set (Site dim)) =>
    move x d ∈ S ∧ (∀ y ∈ S, span (move x d) y ≤ n) ∧
    ∀ y ∈ S, y ∉ insert x U → ∀ b, 0 < (c (leg y b)).1 →
      move y b ∈ insert x U ∨ move y b ∈ S
  let T := insert x {y | ∃ d S, P d S ∧ y ∈ S}
  refine ⟨T, mem_insert _ _, ?_, ?_⟩
  · rintro y (rfl | ⟨d, S, hp, hy⟩)
    · simp [span]
    · exact (span_move _ _ d).trans (Nat.succ_le_succ (hp.2.1 _ hy))
  · rintro y hy yu b hb
    by_cases eq : y = x
    · subst y
      by_cases hu : move x b ∈ U
      · exact .inl hu
      · obtain ⟨S, hp⟩ := no b yu hu hb
        exact .inr (.inr ⟨b, S, hp, hp.1⟩)
    obtain ⟨d, S, hp, hy⟩ := hy.resolve_left eq
    rcases hp.2.2 y hy (by simp [yu, eq]) b hb with (hx | hu) | hs
    · exact .inr (.inl hx)
    · exact .inl hu
    · exact .inr (.inr ⟨d, S, hp, hs⟩)

/-- Candidate edge sets of nearest-neighbor walks. Only sets of size n will
be used for the probability bound. -/
def supports (x : (Site dim)) : ℕ → Finset (Finset (Edge dim))
  | 0 => {∅}
  | n+1 => Finset.univ.biUnion fun d : (Dir dim) =>
      (supports (move x d) n).image fun F => insert (leg x d) F

theorem supports_card (hD : dim ≤ 4) (x : (Site dim)) (n : ℕ) : (supports x n).card ≤ 8^n := by
  induction n generalizing x with
  | zero => simp [supports]
  | succ n ih =>
    rw [supports, pow_succ']
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _d : (Dir dim), 8^n := Finset.sum_le_sum fun d _ => Finset.card_image_le.trans (ih _)
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Dir, Fintype.card_prod,
          Fintype.card_bool, Fintype.card_fin]
        exact Nat.mul_le_mul_right _ (by omega)

theorem escape_support {c : (Layer dim)} {U : Set (Site dim)} {x : (Site dim)} {n : ℕ}
    (h : ¬Trapped c U x n) :
    ∃ F ∈ supports x n, F.card = n ∧
      ∀ e ∈ F, e.1 ∉ U ∧ tip e ∉ U ∧ 0 < (c e).1 := by
  induction n generalizing U x with
  | zero => exact ⟨∅, by simp [supports], rfl, by simp⟩
  | succ n ih =>
    obtain ⟨d, hx, hy, ha, h'⟩ := escape_step h
    obtain ⟨F, hf, hn, good⟩ := ih h'
    have fresh : leg x d ∉ F := by
      intro he
      have h1 := (good _ he).1
      have h2 := (good _ he).2.1
      rcases d with ⟨_ | _, b⟩ <;> simp [leg, tip] at h1 h2
    refine ⟨insert (leg x d) F, ?_, (Finset.card_insert_of_notMem fresh).trans (congrArg Nat.succ hn), ?_⟩
    · rw [supports]
      exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, Finset.mem_image_of_mem _ hf⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | hF
      · refine ⟨?_, ?_, ha⟩ <;> rcases d with ⟨_ | _, b⟩ <;>
          simp_all [leg, move, tip]
      · obtain ⟨ha, hb, hc⟩ := good _ hF
        exact ⟨fun hmem => ha (.inr hmem), fun hmem => hb (.inr hmem), hc⟩

def active : Set Clock := {c | 0 < c.1}

theorem measurable_active : MeasurableSet active :=
  measurableSet_lt measurable_const measurable_fst

theorem rate_eq (s : ℝ) (hs : 0 < s) : (rate s : ℝ) = s / pieces s :=
  Real.coe_toNNReal _ (by positivity)

theorem rate_small (s : ℝ) (hs : 0 < s) : (rate s : ℝ) ≤ 1/16 := by
  rw [rate_eq s hs, div_le_iff₀ (by unfold pieces; positivity), pieces]
  push_cast
  linarith [Nat.le_ceil (16*s)]

theorem clock_active (s : ℝ) : (clockLaw s).real active = 1 - Real.exp (-(rate s : ℝ)) := by
  have eq : active = ({0} ×ˢ (univ : Set (ℕ → unitInterval)))ᶜ := by
    ext c
    simp [active, Nat.pos_iff_ne_zero]
  rw [eq, measureReal_compl ((measurableSet_singleton _).prod MeasurableSet.univ),
    probReal_univ, measureReal_def, clockLaw, Measure.prod_prod, measure_univ, mul_one,
    ← measureReal_def, poissonMeasure_real_singleton]
  simp

def allActive (F : Finset (Edge dim)) : Set (Layer dim) := (F : Set (Edge dim)).pi (fun _ => active)

theorem active_prob (s : ℝ) (hs : 0 < s) (F : Finset (Edge dim)) :
    (layerLaw dim s).real (allActive F) ≤ (1/16 : ℝ)^F.card := by
  rw [measureReal_def, allActive, layerLaw, Measure.infinitePi_pi _ (fun _ _ => measurable_active),
    Finset.prod_const, ENNReal.toReal_pow]
  refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ _
  rw [← measureReal_def, clock_active]
  linarith [rate_small s hs, Real.add_one_le_exp (-(rate s : ℝ))]

theorem trap_tail (hD : dim ≤ 4) (s : ℝ) (hs : 0 < s) (x : (Site dim)) (n : ℕ) :
    (layerLaw dim s).real {c | ¬Trapped c ∅ x n} ≤ (1/2 : ℝ)^n := by
  let fs := (supports x n).filter fun F => F.card = n
  have sub : {c | ¬Trapped c ∅ x n} ⊆ ⋃ F ∈ fs, allActive F := by
    intro c hc
    obtain ⟨F, hf, hn, good⟩ := escape_support hc
    exact mem_iUnion₂.mpr ⟨F, Finset.mem_filter.mpr ⟨hf, hn⟩, fun e he => (good e he).2.2⟩
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le fs allActive).trans
  have size : fs.card ≤ 8^n := (Finset.card_filter_le _ _).trans (supports_card hD _ _)
  calc
    _ ≤ ∑ _F ∈ fs, (1/16 : ℝ)^n := Finset.sum_le_sum fun F hf => by
      simpa only [(Finset.mem_filter.mp hf).2] using active_prob s hs F
    _ = fs.card * (1/16 : ℝ)^n := by simp
    _ ≤ (8 : ℝ)^n * (1/16 : ℝ)^n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

theorem ae_trapped (hD : dim ≤ 4) (s : ℝ) (hs : 0 < s) :
    ∀ᵐ c ∂layerLaw dim s, ∀ x, ∃ n, Trapped c ∅ x n := by
  refine ae_all_iff.mpr fun x => ?_
  rw [ae_iff]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
  refine Eventually.of_forall fun n => le_trans ?_ (trap_tail hD s hs x n)
  exact measureReal_mono (fun c hc hn => hc ⟨n, hn⟩) (measure_ne_top _ _)

end Toth34

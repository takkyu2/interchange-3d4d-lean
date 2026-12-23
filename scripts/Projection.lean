module

import Solution

/-!
Independent consumer checks for the two main theorems, restating them with the
actual integer side length `N` and expanding the infinite-cycle event over all
positive iterates, together with the first-rank torus implication. This file is
a downstream check and is never imported by the submission proof graph.
-/

open Toth34 Classical MeasureTheory Filter Topology Function
namespace Restated
noncomputable section

variable {d : ℕ}

def fraction (d : ℕ) (s : ℝ) (N : ℕ) : ℝ :=
  ∫ ω, ∑ C ∈ (sites d (N-3)).image (orbitIn (sites d (N-3)) (box s (N-3) ω)),
      ((C.card:ℝ) / (N:ℝ)^d)^2 ∂law d s

theorem full_limit (d : ℕ) (s : ℝ) :
    liminf (fraction d s) atTop = liminf (pairProb d s) atTop := by
  rw [← liminf_nat_add (fraction d s) 3]
  congr 1
  ext L
  simpa only [fraction,Nat.add_sub_cancel] using (cycle_fraction d L s).symm

theorem return_event (s : ℝ) :
    theta d s = (law d s).real {ω | ∀ n : ℕ, 1 ≤ n → (lattice s ω)^[n] 0 ≠ 0} := by
  unfold theta
  apply congrArg (law d s).real
  ext ω
  change InfiniteAt (lattice s ω) 0 ↔ _
  constructor
  · intro h n hn
    cases n with
    | zero => omega
    | succ n => exact h n
  intro h n; exact h _ (Nat.succ_pos _)

theorem orbit_equivalence {X : Type} {π : X → X} (h : Injective π) (x : X) :
    InfiniteAt π x ↔ (Set.range (fun n : ℕ => π^[n] x)).Infinite := by
  constructor
  · intro hn
    apply Set.infinite_range_of_injective
    have ne {i j : ℕ} (e : i < j) : π^[i] x ≠ π^[j] x := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_lt e
      intro eq
      rw [show i + m + 1 = i + (m+1) by omega,iterate_add_apply] at eq
      exact hn m ((h.iterate i) eq).symm
    intro i j eq
    rcases lt_trichotomy i j with e|e|e
    · exact (ne e eq).elim
    · exact e
    exact (ne e eq.symm).elim
  intro hi i e
  have p : IsPeriodicPt π (i+1) x := e
  apply hi
  refine ((Set.finite_Iio (i+1)).image (fun n => π^[n] x)).subset ?_
  rintro _ ⟨n,rfl⟩
  exact ⟨_,Nat.mod_lt n (Nat.succ_pos _),p.iterate_mod_apply n⟩

def Physical (d : ℕ) : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
    IsProbabilityMeasure (law d s) ∧
    (∀ x, Measurable fun ω : Sample d => lattice s ω x) ∧
    (∀ᵐ ω ∂law d s, Bijective (lattice s ω) ∧
      ∀ x n, ∀ᶠ L in atTop, (box s L ω)^[n] x = (lattice s ω)^[n] x) ∧
    0 < (law d s).real {ω | ∀ n : ℕ, 1 ≤ n → (lattice s ω)^[n] 0 ≠ 0} ∧
    0 < liminf (fraction d s) atTop

theorem expanded (h : Existence d) : Physical d := by
  obtain ⟨s₀,h₀,a⟩ := h
  refine ⟨s₀,h₀,fun s hs => ?_⟩
  obtain ⟨⟨p,m,b⟩,_,t,l⟩ := a s hs
  exact ⟨p,m,b,by rwa [← return_event],by rwa [full_limit]⟩

theorem three : Physical 3 := expanded Toth34.three_dimensions
theorem four : Physical 4 := expanded Toth34.four_dimensions

/-- Computing with a product law checks that diagonal pairs are included. -/
theorem independent_sites {X : Type} (V : Finset X) [Nonempty V] (π : X → X) :
    pairMass V π = ((uniform V).pair (uniform V)).prob
      (fun z => ∃ n : ℕ, π^[n] z.1.val = z.2.val) := by
  rw [Readers.Law.prob,Readers.Law.pair_E,uniform_E]
  simp_rw [uniform_E, ← Finset.sum_div]
  have row (x : X) :
      (∑ y : V, ind (∃ n : ℕ, π^[n] x = y.val)) = (orbitIn V π x).card := by
    rw [← Finset.sum_subtype V (fun _ => Iff.rfl) (fun y => ind (∃ n : ℕ, π^[n] x = y))]
    simp [ind,orbitIn,Finset.sum_boole]
  simp_rw [row]
  rw [← Finset.sum_subtype V (fun _ => Iff.rfl) (fun x => ((orbitIn V π x).card : ℝ))]
  simp [pairMass,vol,div_div,pow_two]

def large (V : Finset (Site d)) (ε : ℝ) (π : Site d → Site d) : Prop :=
  ∃ x ∈ V, ε * V.card ≤ ((orbitIn V π x).card : ℝ)

def rankOne (d : ℕ) (s ε : ℝ) (L : ℕ) : ℝ :=
  (law d s).real {ω | large (sites d L) ε (box s L ω)}

theorem largest_bound (d : ℕ) (s ε : ℝ) (hε : 0 < ε) (L : ℕ) :
    pairProb d s L ≤ ε + rankOne d s ε L := by
  let V := sites d L
  let A := {ω | large V ε (box s L ω)}
  have hm : MeasurableSet A := Torus.measurable_event s L (large V ε)
  have ic := integrable_const (μ := law d s) ε
  have ia : Integrable (A.indicator (1 : Sample d → ℝ)) (law d s) :=
    (integrable_const (μ := law d s) (1:ℝ)).indicator hm
  have z : ∀ ω, pairMass V (box s L ω) ≤ ε + A.indicator (1 : Sample d → ℝ) ω := by
    intro ω
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h,Pi.one_apply]
      exact (pairMass_mem _ _).2.trans (le_add_of_nonneg_left hε.le)
    rw [Set.indicator_of_notMem h,add_zero]
    have hv : 0 < (V.card:ℝ) := by
      dsimp [V]; rw [(Torus.sizes d L).1]; positivity
    rw [pairMass,div_le_iff₀ (by positivity)]
    refine (Finset.sum_le_card_nsmul V _ (ε*V.card)
      (fun i hi => le_of_not_ge (fun hh => h ⟨i,hi,hh⟩))).trans_eq ?_
    rw [nsmul_eq_mul]; ring
  have a := integral_mono (pair_integrable d L s) (ic.add ia) z
  simp only [Pi.add_apply] at a
  rw [integral_add ic ia,integral_indicator_one hm] at a
  simpa [rankOne,A,V,pairProb] using a

/-- The large-time, first-rank implication at issue in Ioffe–Tóth, §1.6. -/
def rankStatement (d : ℕ) : Prop :=
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s ≥ s₀, ∃ c : ℝ, 0 < c ∧
      ∀ ε ∈ Set.Ioc (0:ℝ) c, c ≤ liminf (rankOne d s ε) atTop

theorem rank_one (e : Existence d) : rankStatement d := by
  obtain ⟨s₀,h₀,h⟩ := e
  refine ⟨s₀,h₀,fun s hs => ?_⟩
  let a := liminf (pairProb d s) atTop
  have ha : 0 < a := (h s hs).2.2.2
  refine ⟨a/4,by positivity,fun ε hε => ?_⟩
  have hup : ∀ᶠ L in atTop, rankOne d s ε L ≤ 1 :=
    Eventually.of_forall fun _ => measureReal_le_one
  apply le_liminf_of_le (isBoundedUnder_of_eventually_le hup).isCoboundedUnder_ge
  have hlow := eventually_lt_of_lt_liminf (u := pairProb d s) (f := atTop)
    (half_lt_self ha) (isBoundedUnder_of_eventually_ge (Eventually.of_forall (pair_nonneg d s)))
  filter_upwards [hlow] with L hL
  linarith only [ha,hL,hε.2,largest_bound d s ε hε.1 L]

theorem first_rank_both_dimensions : rankStatement 3 ∧ rankStatement 4 :=
  ⟨rank_one three_dimensions,rank_one four_dimensions⟩

set_option pp.fullNames true
#print axioms three
#print axioms four
#print axioms orbit_equivalence
#print axioms independent_sites
#print axioms first_rank_both_dimensions

end
end Restated

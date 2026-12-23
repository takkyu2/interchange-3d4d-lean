module

public import Toth34.Conclusion
public import Toth34.Fractions
public import Toth34.LocalAction

@[expose] public section
noncomputable section
open Classical MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Toth34

theorem clock_construction (d : ℕ) (hd : d ≤ 4) (s : ℝ) (hs : 0 < s) :
    Construction d s ∧ Limits d s ∧
    MeasurePreserving (fun ω : Sample d => fun e => ∑ i ∈ Finset.range (pieces s), (ω i e).1)
      (law d s) (Measure.infinitePi fun _ : Edge d => poissonMeasure s.toNNReal) ∧
    (∀ F : Finset (Edge d), ∀ w : List (Edge d), (∀ e ∈ w, e ∈ F) →
      (law d s).real {ω | (List.range (pieces s)).flatMap
        (fun i => (word F (ω i)).map Prod.fst) = w} =
        Real.exp (-(F.card:ℝ)*s) * s^w.length / w.length.factorial) ∧
    (∀ L, (sites d L).card = (L+3)^d ∧ (bonds d L).card = (L+3)^d * d) ∧
    (∀ L, ∀ ω : Sample d, Function.Bijective (box s L ω) ∧
      ∀ x ∉ sites d L, box s L ω x = x) := by
  exact ⟨construction hd s hs, limits hd s hs, Period.all_counts s hs,
    fun F w hw => Period.full_law s hs F w hw, Torus.sizes d, Torus.permutation s⟩

theorem finite_to_infinite (d : ℕ) (hd : 0 < d) (h4 : d ≤ 4) (s : ℝ) (hs : 0 < s) :
    (∀ a L : ℕ, pairProb d s L ≤ (a : ℝ) / (sites d L).card + torusTail d s a L) ∧
    liminf (pairProb d s) atTop ≤ theta d s := by
  exact ⟨pair_cutoff d s, bridge hd h4 hs⟩

theorem three_dimensions : Existence 3 :=
  (torus_estimates (d := 3) (by decide) (by decide)).existence (by decide) (by decide)

theorem four_dimensions : Existence 4 :=
  (torus_estimates (d := 4) (by decide) (by decide)).existence (by decide) (by decide)

end Toth34

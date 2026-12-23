module

public import Toth34.Bridge

/-! Pathwise identification on every finite closed set, independent of the chosen set. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Function
namespace Toth34

theorem lattice_action (d : ℕ) (hd : d ≤ 4) (s : ℝ) (hs : 0 < s) :
    ∀ᵐ ω ∂law d s, ∃ P : ℕ → Site d → Site d,
      (∀ i, Injective (fun t : Tick d => (ω i t.1).2 t.2) ∧ Bijective (P i) ∧
        ∀ x, (∃ S, x ∈ S ∧ ClosedLayer (ω i) S) ∧
          ∀ S, x ∈ S → ClosedLayer (ω i) S → P i x = localRun S (ω i) x) ∧
      ∀ x, lattice s ω x = (List.range (pieces s)).foldl (fun y i => P i y) x := by
  have ht : ∀ᵐ ω ∂law d s, ∀ i, Injective (Slots.time (ω i)) := ae_all_iff.mpr fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => layerLaw d s) i).quasiMeasurePreserving.ae
      (Slots.no_ties s)
  filter_upwards [ae_regular hd s hs, ht] with ω hω a
  choose P hp using fun i => (hω i).limit
  refine ⟨P,?_,?_⟩
  · intro i
    refine ⟨a i,(hp i).1,fun x => ⟨?_,?_⟩⟩
    · obtain ⟨k,hk⟩ := hω i x
      obtain ⟨S,hS,hx,_⟩ := hk.closed
      exact ⟨S,hx,hS⟩
    intro S hx hS
    obtain ⟨L,e,b⟩ := (((hp i).2 x).and (hS.stable hx).1).exists
    exact e.symm.trans b
  intro x
  apply eq_lattice_of_eventually
  unfold box
  generalize List.range (pieces s) = l
  induction l using List.reverseRecOn with
  | nil => exact Eventually.of_forall fun _ => rfl
  | append_singleton l i ih =>
    filter_upwards [ih,(hp i).2 (l.foldl (fun y j => P j y) x)] with L e b
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,e]
    exact b

end Toth34

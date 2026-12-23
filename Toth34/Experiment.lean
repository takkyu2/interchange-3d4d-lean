module

public import Toth34.Increment

/-! One joint experiment for the clock, the other pins, and the failure field. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers
variable {X I : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X] [Nonempty X]
  {G : Ground X} {s : Horizon} {D : Spatial G s} {p : I → Law Bool}
  {C : Circuit I X} {a : Levels}

abbrev Outcome (I X : Type) := (Finset (I × X) × Finset X) × (I → Bool)

structure Experiment (C : Circuit I X) (p : I → Law Bool) (D : Spatial G s) (a : Levels) where
  E : Finset (I × X)
  i : I
  T : Finset X
  ρ : ℝ
  A : Law (Finset (I × X))
  shape : D.tests T
  ne : T.Nonempty
  lo : a.δ ≤ ρ
  hi : ρ ≤ a.p
  fits : D.Fits a
  fail : (A.union (pinLaw X i (Levels.count T.card ρ))).E (fun R =>
    (C.deck p).clock.prob fun w => ¬ (C.deck p).Good a (E ∪ face i T ∪ R) w) ≤ a.δ/8
  sparse : ∀ U, (C.deck p).SparseBound a D.tests (A.union (pinLaw X i (Levels.count T.card ρ)))
    (E ∪ face i T ∪ U)

namespace Experiment

variable (e : Experiment C p D a)

def K := Levels.count e.T.card e.ρ
def pins := e.A.union (pinLaw X e.i e.K)
def μ : Law (Outcome I X) := (e.A.pair (chooseSet X (e.K / vol X))).pair (joint p)

def pin (o : Outcome I X) := e.E ∪ face e.i e.T ∪ (o.1.1 ∪ face e.i o.1.2)
def good (o : Outcome I X) := (C.deck p).Good a (e.pin o) o.2
def ok (o : Outcome I X) := e.good o ∧ D.failureOK e.T e.K o.1.2

theorem μ_E (f : Outcome I X → ℝ) : e.μ.E f =
    e.A.E fun U => (chooseSet X (e.K / vol X)).E fun F => (joint p).E fun w => f ((U,F),w) := by
  rw [μ,Law.pair_E,Law.pair_E]

theorem μ_clock (f : (I → Bool) → ℝ) :
    e.μ.E (fun o => f o.2) = (joint p).E f := by simp [μ_E]

theorem aggregate (f : Finset (I × X) → (I → Bool) → ℝ) :
    e.μ.E (fun o => f (e.pin o) o.2) =
      e.pins.E fun R => (joint p).E (f (e.E ∪ face e.i e.T ∪ R)) := by
  rw [μ_E,pins,Law.union_E]
  simp_rw [pin_E]
  rfl

theorem clock_pos {o : Outcome I X} (ho : 0 < e.μ.mass o) : 0 < (joint p).mass o.2 := by
  by_contra! hn
  have g := le_antisymm hn ((joint p).nonneg _)
  simp [μ,Law.pair,g] at ho

theorem pin_T (o : Outcome I X) : face e.i e.T ⊆ e.pin o :=
  subset_union_right.trans subset_union_left

theorem pin_F (o : Outcome I X) : face e.i o.1.2 ⊆ e.pin o :=
  subset_union_right.trans subset_union_right

theorem tpos : 0 < (e.T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr e.ne)
theorem rpos : 0 < e.ρ := a.pos.trans_le e.lo
theorem kpos : 0 < e.K := div_pos (mul_pos (by norm_num) e.tpos) e.rpos

theorem kmin : 2*(e.T.card:ℝ) ≤ e.K := by
  rw [K,Levels.count,le_div_iff₀ e.rpos]
  nlinarith [e.tpos,e.hi,a.lt]

theorem kmax : e.K ≤ vol X := by
  have h : e.K ≤ Levels.count e.T.card a.δ :=
    div_le_div_of_nonneg_left (by positivity) a.pos e.lo
  linarith [e.fits.cap _ e.shape,e.kpos]

theorem placed {o : Outcome I X} (ho : e.ok o) : Placement D e.T o.1.2 e.K :=
  ⟨e.shape,e.ne,e.kmin,ho.2⟩

theorem not_ok : e.μ.prob (fun o => ¬ e.ok o) ≤ a.δ/8 + (4/e.K + a.δ/16) := by
  have h : e.μ.prob (fun o => ¬ e.good o) ≤ a.δ/8 := by
    rw [Law.prob]
    unfold good
    rw [e.aggregate (fun R w => ind (¬ (C.deck p).Good a R w))]
    exact e.fail
  have g : e.μ.prob (fun o => ¬ D.failureOK e.T e.K o.1.2) ≤ 4/e.K + a.δ/16 := by
    simp only [Law.prob,μ_E,Law.const]
    exact e.fits.typical _ e.shape e.ne e.ρ e.lo e.hi
  refine le_trans ?_ (add_le_add h g)
  rw [Law.prob,Law.prob,Law.prob,← Law.add]
  apply Law.mono
  intro o
  exact (ind_mono (fun h => not_and_or.mp h)).trans (ind_or _ _)

theorem mean :
    C.wiring.testMean p e.E (face e.i e.T) e.pins =
      e.μ.E (fun o => C.returnSum p (e.pin o) o.2 e.i e.T) / e.T.card := by
  rw [C.mean_eq,e.aggregate (fun R w => C.returnSum p R w e.i e.T)]

end Experiment
end Toth34

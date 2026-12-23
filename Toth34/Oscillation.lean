module

public import Toth34.LocalBound
public import Toth34.Travel
public import Toth34.Mass

/-! The spatial input to the two-end argument. A common comparison value is essential. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers
variable {X I : Type} [DecidableEq X] [Fintype X]

structure Horizon where
  u : ℝ
  R : ℕ
  β : ℝ
  ε : ℝ
  up : 0 < u
  bp : 0 < β
  ep : 0 ≤ ε
  radius : 512 * u ≤ R

def Horizon.error (s : Horizon) := 40*s.β/s.u + 6*(s.ε + 1/s.u)

/-- Data for the local energy estimate. The same z is used on both sets of sources. -/
structure Spatial (G : Ground X) (s : Horizon) where
  tests : Finset X → Prop
  wide : Finset X → Prop
  incl : ∀ A, tests A → wide A
  bad : Finset X → X → Prop
  regular : ∀ O f, UnitVal f → ∃ (z : ℝ) (a : X → ℝ),
    (0 ≤ z ∧ z ≤ 1) ∧ (∀ x, 0 ≤ a x) ∧
    (∀ x y, y ∉ O → G.dist x y ≤ s.R → ¬ bad O x → |f y - z| ≤ a x) ∧
    (∀ A, wide A → ∑ x ∈ A, (a x)^2 ≤ s.β * G.energy O f)

variable [Nonempty X] {G : Ground X} {s : Horizon}

namespace Spatial

def Rare (D : Spatial G s) (a : Levels) :=
  ∀ {Ω : Type} [Fintype Ω] (p : Law Ω) (good : Ω → Prop) (O : Ω → Finset X),
    (∀ T, D.tests T → p.prob (fun w => good w ∧ T ⊆ O w) ≤ a.p ^ T.card) →
    ∀ x, p.prob (fun w => good w ∧ D.bad (O w) x) ≤ s.ε

def failureOK (D : Spatial G s) (T : Finset X) (K : ℝ) (F : Finset X) :=
  K/2 ≤ F.card ∧ Disjoint F T ∧ D.wide F

def Typical (D : Spatial G s) (a : Levels) :=
  ∀ T, D.tests T → T.Nonempty → ∀ ρ : ℝ, a.δ ≤ ρ → ρ ≤ a.p →
    let K := Levels.count T.card ρ
    (chooseSet X (K / vol X)).prob (fun F => ¬ D.failureOK T K F) ≤ 4/K + a.δ/16

/-- The estimates to be supplied by the lattice, at a fixed volume. -/
structure Fits (D : Spatial G s) (a : Levels) : Prop where
  error : s.error ≤ a.δ/8
  cap : ∀ T, D.tests T → 2 * Levels.count T.card a.δ ≤ vol X
  few : FewExceptions a D.tests
  initial : a.N₀ ≤ vol X
  rare : D.Rare a
  typical : D.Typical a

end Spatial

namespace Circuit
variable [DecidableEq I] [Fintype I] (C : Circuit I X)
  (p : I → Law Bool) (q : ℝ) (P : Finset (I × X)) (w : I → Bool)

omit [Nonempty X] in
theorem spur (hp : ∀ i, (p i).mass true = q) (i : I) :
    (C.heat p P w).t i ≤ extra q w i := by
  simp only [heat,extra]
  split
  · rw [hp]
    exact le_add_of_nonneg_right (ind_mem _).1
  exact le_add_of_nonneg_left ((p i).nonneg true |>.trans_eq (hp i))

omit [Nonempty X] [DecidableEq I] [Fintype I] in
theorem test_function (H : Heat I X) (x : X) (l : List I) (z : ℝ)
    (f : X → ℝ) (hf : UnitVal f) (hz : 0 ≤ z ∧ z ≤ 1)
    (O : Finset X) (h : OnFree O (H.run l (spike x)))
    (a : ℝ) (ha : 0 ≤ a) (b : Prop)
    (he : ∀ y, y ∉ O → G.dist x y ≤ s.R → ¬ b → |f y - z| ≤ a) :
    |dot (H.run l (spike x)) f - z| ≤
      a + (ind b + H.run l.reverse (G.far x s.R) x) := by
  let g := H.run l (spike x)
  have g0 : UnitVal g := H.unit l (fun _ => ind_mem _)
  have c (r : ℝ) : dot g (fun _ => r) = r := by
    have d (l : List I) : H.run l (fun _ => r) = fun _ => r := by
      induction l with
      | nil => rfl
      | cons i l ih => simp only [Heat.cons,Heat.step,Bond.mix_const,ih]
    unfold g
    rw [H.adjoint,d,dot_spike]
  have t : dot g (G.far x s.R) = H.run l.reverse (G.far x s.R) x := by
    unfold g; rw [H.adjoint,dot_spike]
  rw [← t,← c a,← c (ind b),← c z]
  unfold dot
  rw [← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro y _
  by_cases hy : y ∈ O
  · have z0 : g y = 0 := h y hy
    change |g y * _ - _| ≤ _
    simp [z0]
  rw [← mul_sub,abs_mul,abs_of_nonneg (g0 y).1,← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (g0 y).1
  have hb : |f y - z| ≤ 1 := abs_le.mpr
    ⟨by linarith [(hf y).1],by linarith [(hf y).2]⟩
  by_cases d : b
  · rw [ind_true d]
    exact hb.trans (by linarith [show 0 ≤ G.far x s.R y from (ind_mem _).1])
  rw [ind_false d,zero_add]
  by_cases hr : G.dist x y ≤ s.R
  · exact (he y hy hr d).trans (le_add_of_nonneg_right (ind_mem _).1)
  rw [Ground.far,ind_true (not_le.mp hr)]
  linarith

end Circuit
end Toth34

module

public import Toth34.Experiment

/-! A forced pin is another deterministic pin. No independence from the exposed loops is used. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers
variable {X I : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X] [Nonempty X]
  {G : Ground X} {s : Horizon} {D : Spatial G s} {p : I → Law Bool}
  {C : Circuit I X} {a : Levels}

namespace Experiment

variable (e : Experiment C p D a)

theorem extra (U : Finset (I × X)) (j : I) (x : X) :
    e.μ.prob (fun o =>
      (C.deck p).Good a (e.pin o ∪ U) o.2 ∧
      D.bad (C.blocked (e.pin o ∪ U) o.2 j) x) ≤ s.ε := by
  apply e.fits.rare
  intro T ht
  simp only [Circuit.blocked,← face_sub]
  unfold Law.prob
  rw [e.aggregate (fun R w =>
    ind ((C.deck p).Good a (R ∪ U) w ∧ face j T ⊆ Route.dead (C.perm w) (R ∪ U)))]
  have eq (R : Finset (I × X)) : e.E ∪ face e.i e.T ∪ R ∪ U =
      e.E ∪ face e.i e.T ∪ U ∪ R := by rw [union_assoc,union_comm R,← union_assoc]
  simp_rw [eq]
  exact e.sparse U j T ht

theorem inserted (x : X) (f : Finset (I × X) → (I → Bool) → ℝ) :
    e.μ.E (fun o => ind (x ∈ o.1.2) * f (e.pin o) o.2) =
    e.K/vol X * e.μ.E (fun o => f (e.pin o ∪ {(e.i,x)}) o.2) := by
  have t := div_pos e.kpos (vol_pos X)
  have h : e.K/vol X ≤ 1 := (div_le_iff₀ (vol_pos X)).mpr (by simpa using e.kmax)
  rw [μ_E,μ_E,← Law.const_mul]
  apply Law.congr
  intro R
  simp_rw [Law.const_mul]
  rw [choose_force t.le h]
  congr 1
  apply Law.congr
  intro F
  apply Law.congr
  intro w
  have b : e.pin ((R,insert x F),w) = e.pin ((R,F),w) ∪ {(e.i,x)} := by
    simp [pin,face]
  rw [b]

theorem μ_fail (f : (I → Bool) → ℝ) (x : X) :
    e.μ.E (fun o => ind (x ∈ o.1.2) * f o.2) = e.K/vol X * (joint p).E f := by
  rw [e.inserted x (fun _ => f),e.μ_clock]

theorem bad (j : I) (x : X) :
    e.μ.E (fun o => ind (e.ok o) * ind (D.bad (C.blocked (e.pin o) o.2 j) x)) ≤ s.ε := by
  have h := e.extra ∅ j x
  simp only [union_empty,Law.prob] at h
  refine le_trans ?_ h
  apply Law.mono
  intro o
  rw [← ind_and]
  exact ind_mono fun b => ⟨b.1.1,b.2⟩

theorem bad_fail (j : I) (x : X) :
    e.μ.E (fun o => ind (x ∈ o.1.2) *
      (ind (e.ok o) * ind (D.bad (C.blocked (e.pin o) o.2 j) x))) ≤ e.K/vol X * s.ε := by
  have h := mul_le_mul_of_nonneg_left (e.extra {(e.i,x)} j x)
    (div_pos e.kpos (vol_pos X)).le
  unfold Law.prob at h
  rw [← e.inserted x (fun R w => ind ((C.deck p).Good a R w ∧ D.bad (C.blocked R w j) x))] at h
  refine le_trans ?_ h
  apply Law.mono
  intro o
  rw [← ind_and]
  exact mul_le_mul_of_nonneg_left (ind_mono fun b => ⟨b.1.1,b.2⟩) (ind_mem _).1

end Experiment
end Toth34

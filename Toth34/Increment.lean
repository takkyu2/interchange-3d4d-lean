module

public import Toth34.Interpolate

/-! One sweep of the interpolation. A sweep with an original mark pays only the coarse bound. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  {G : Ground X} {s : Horizon} {D : Spatial G s} {p : I → Law Bool}

structure Pace (G : Ground X) (s : Horizon) (p : I → Law Bool) where
  q : ℝ
  n : ℕ
  pos : 0 < q
  small : q ≤ 1/128
  fine : G.edges.card * q ≤ 1
  time : s.u ≤ n*q
  upper : n*q ≤ 2*s.u
  law : ∀ i, (p i).mass true = q

def sweepFire (l : List I) (w : I → Bool) := ind (∃ i ∈ l, w i = true)

namespace Pace
variable (r : Pace G s p) (C : Circuit I X) (P : Finset (I × X)) (w : I → Bool)

omit [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X] in
theorem npos : 0 < (r.n:ℝ) := by
  have h := r.time
  have t := s.up
  exact pos_of_mul_pos_left (lt_of_lt_of_le t h) r.pos.le

theorem loss {rev : Bool} {j k : I} {l : List I} (h : G.Sweep C.edge l)
    (seg : C.Segment rev j l k) (hw : ∀ i ∈ l, w i = false) (f : X → ℝ) :
    1 / r.n * (s.u/10 * G.energy (C.blocked P w j) f) ≤
      sq f - sq ((C.heat p P w).run l f) := by
  have a (i : I) (hi : i ∈ l) : (C.heat p P w).t i =
      if (C.edge i).x ∉ C.blocked P w j ∧ (C.edge i).y ∉ C.blocked P w j then r.q else 0 := by
    simp [Circuit.heat,Circuit.free,(C.quiet P w seg hw).2 i hi,hw i hi,r.law]
  have t := Ground.Sweep.loss (H := C.heat p P w) h f _ r.q r.pos.le
    (by linarith [r.small]) r.fine a
  have u : s.u / r.n ≤ r.q := (div_le_iff₀ r.npos).mpr (by linarith [r.time])
  have b := (mul_le_mul_of_nonneg_right u (G.nonneg _ f)).trans t
  rw [div_eq_mul_inv] at b
  rw [one_div]
  linarith

theorem increment {T F : Finset X} {K : ℝ} (h : Placement D T F K)
    {i j k : I} {l m : List I} {rev : Bool}
    (prev : C.Segment rev i l j) (cur : C.Segment rev j m k) (sweep : G.Sweep C.edge m)
    (ht : face i T ⊆ P) (hf : face i F ⊆ P)
    (f : X → ℝ) (hu : UnitVal f) (ft : ∀ x ∈ T, f x = 1) (ff : ∀ x ∈ F, f x = 0)
    (t : ℝ) (t0 : 0 ≤ t) (t1 : t + 1/r.n ≤ 1) :
    sq ((C.heat p P w).run (l ++ m) (data T F f (t + 1/r.n))) ≤
      sq ((C.heat p P w).run l (data T F f t)) +
        1/r.n * (D.expense C r.q P w l j T F K + 2*T.card*sweepFire m w) := by
  let H := C.heat p P w
  let g := H.run l (data T F f (t + 1/r.n))
  have hn := one_div_nonneg.mpr r.npos.le
  have hg : UnitVal g := H.unit _ (h.clamps hu ft ff (add_nonneg t0 hn) t1)
  have v : sq g ≤ sq (H.run l (data T F f t)) +
      1/r.n * (2 * dot (H.run l (signal T F)) g) := data_increment H l T F f t _
  rw [Heat.append]
  change sq (H.run m g) ≤ sq (H.run l (data T F f t)) + _
  by_cases a : ∃ i ∈ m, w i = true
  · have hg' := h.coarse H l hg
    have y : 0 ≤ D.expense C r.q P w l j T F K := by
      unfold Spatial.expense
      have h₁ := D.charge_nonneg C r.q P w r.pos.le l j T
      have h₂ := D.charge_nonneg C r.q P w r.pos.le l j F
      have h₃ := h.kpos
      have u := s.up
      have b := s.bp
      positivity
    refine ((H.contraction m g).trans v).trans (add_le_add le_rfl ?_)
    rw [sweepFire,ind_true a,mul_one]
    exact mul_le_mul_of_nonneg_left (by linarith) hn
  have b := h.force C p r.q P w r.law prev ht hf g hg
  have y := r.loss C P w sweep cur (by simpa using a) g
  change 2 * dot (H.run l (signal T F)) g ≤ _ at b
  change _ ≤ sq g - sq (H.run m g) at y
  rw [sweepFire,ind_false a,mul_zero,add_zero]
  linarith only [v,y,mul_le_mul_of_nonneg_left b hn]

end Pace
end Toth34

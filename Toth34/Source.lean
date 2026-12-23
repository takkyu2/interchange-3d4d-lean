module

public import Toth34.Oscillation

/-! Transport of sources. The common comparison value cancels between test and failure pins. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers
variable {X I : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  {G : Ground X} {s : Horizon} (D : Spatial G s) (C : Circuit I X)
  (p : I → Law Bool) (q : ℝ) (P : Finset (I × X)) (w : I → Bool)

namespace Spatial

def charge (l : List I) (j : I) (A : Finset X) :=
  ∑ x ∈ A, (ind (D.bad (C.blocked P w j) x) + G.escape C.edge q l s.R w x)

theorem charge_nonneg (hq : 0 ≤ q) (l : List I) (j : I) (A : Finset X) :
    0 ≤ D.charge C q P w l j A := sum_nonneg fun _ _ =>
  add_nonneg (ind_mem _).1 (Ground.escape_nonneg _ _ hq _ _ _ _)

def expense (l : List I) (j : I) (T F : Finset X) (K : ℝ) :=
  40*s.β/s.u*T.card + 2*D.charge C q P w l j T +
    4*T.card/K*D.charge C q P w l j F

omit [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X] in
theorem young (s : Horizon) (v : ℝ) : 2*v ≤ s.u/(20*s.β)*v^2 + 20*s.β/s.u := by
  have h := s.up
  have g := s.bp
  field_simp
  nlinarith [sq_nonneg (s.u*v - 20*s.β)]

theorem source (hp : ∀ i, (p i).mass true = q) {i j : I} {l : List I} {rev : Bool}
    (seg : C.Segment rev i l j) (A : Finset X) (hA : face i A ⊆ P)
    (f : X → ℝ) (hf : UnitVal f) (z : ℝ) (hz : 0 ≤ z ∧ z ≤ 1)
    (a : X → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hl : ∀ x y, y ∉ C.blocked P w j → G.dist x y ≤ s.R → ¬ D.bad (C.blocked P w j) x →
      |f y - z| ≤ a x)
    (hh : ∑ x ∈ A, (a x)^2 ≤ s.β * G.energy (C.blocked P w j) f) :
    2 * |dot ((C.heat p P w).run l (mark A)) f - A.card * z| ≤
      s.u/20 * G.energy (C.blocked P w j) f + 20*s.β/s.u*A.card +
      2*D.charge C q P w l j A := by
  let H := C.heat p P w
  let O := C.blocked P w j
  have point (x : X) (hx : x ∈ A) :
      2 * |dot (H.run l (spike x)) f - z| ≤ s.u/(20*s.β)*(a x)^2 + 20*s.β/s.u +
        2*(ind (D.bad O x) + G.escape C.edge q l s.R w x) := by
    have free : x ∉ C.blocked P w i := by
      intro h
      exact Route.mem_dead.mp ((in_slice _ _ _).mp h)
        (Route.pin_live _ (hA (by simp [hx])))
    have b := Circuit.test_function (G := G) (s := s) H x l z f hf hz O
      (C.carry p P w seg _ (Circuit.OnFree.spike free)) (a x) (ha x) (D.bad O x) (hl x)
    have c : H.run l.reverse (G.far x s.R) x ≤ G.escape C.edge q l s.R w x :=
      grow.dominates _ (C.spur p q P w hp) l (fun _ => (ind_mem _).1) _
    linarith only [b,c,young s (a x)]
  rw [Heat.source,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)) ?_
  have e := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at e
  refine e.trans (add_le_add ?_ le_rfl)
  rw [mul_comm  _ (20*s.β/s.u)]
  apply add_le_add _ le_rfl
  have h := s.bp
  have g := s.up
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ s.u/(20*s.β))).trans_eq
    (by field_simp)

end Spatial
end Toth34

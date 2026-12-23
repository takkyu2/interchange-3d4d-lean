module

public import Toth34.Source

/-! Transfer equal masses of the two signs using one common spatial comparison. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers
variable {X I : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  {G : Ground X} {s : Horizon} (D : Spatial G s) (C : Circuit I X)
  (p : I → Law Bool) (q : ℝ) (P : Finset (I × X)) (w : I → Bool)

def signal (T F : Finset X) (x : X) :=
  mark T x + (-(T.card : ℝ) / F.card) * mark F x

structure Placement (D : Spatial G s) (T F : Finset X) (K : ℝ) : Prop where
  tests : D.tests T
  positive : T.Nonempty
  count : (2:ℝ)*T.card ≤ K
  failure : D.failureOK T K F

variable {D} {T F : Finset X} {K : ℝ}

namespace Placement
variable (h : Placement D T F K)

include h

section
omit [Fintype X]
theorem tpos : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h.positive)
theorem kpos : 0 < K := by linarith [h.count,h.tpos]
theorem fpos : 0 < (F.card:ℝ) := by linarith [h.kpos,h.failure.1]

theorem ratio : T.card / (F.card:ℝ) ≤ 1 :=
  (div_le_iff₀ h.fpos).mpr (by linarith [h.count,h.failure.1])

theorem twice : T.card / (F.card:ℝ) ≤ 2*T.card/K := by
  rw [div_le_div_iff₀ h.fpos h.kpos]
  nlinarith only [mul_le_mul_of_nonneg_left h.failure.1 h.tpos.le]

end

theorem force (hp : ∀ i, (p i).mass true = q) {i j : I} {l : List I} {rev : Bool}
    (seg : C.Segment rev i l j) (ht : face i T ⊆ P) (hf : face i F ⊆ P)
    (f : X → ℝ) (hu : UnitVal f) :
    2 * dot ((C.heat p P w).run l (signal T F)) f ≤
      s.u/10 * G.energy (C.blocked P w j) f + D.expense C q P w l j T F K := by
  let O := C.blocked P w j
  let H := C.heat p P w
  obtain ⟨z,a,hz,ha,hl,hh⟩ := D.regular O f hu
  have A := D.source C p q P w hp seg T ht f hu z hz a ha hl (hh T (D.incl T h.tests))
  have B := D.source C p q P w hp seg F hf f hu z hz a ha hl (hh F h.failure.2.2)
  let b := (T.card : ℝ) / F.card
  have b0 : 0 ≤ b := div_nonneg h.tpos.le h.fpos.le
  have b1 : b ≤ 1 := h.ratio
  have be : b * F.card = T.card := div_mul_cancel₀ _ h.fpos.ne'
  have hq : 0 ≤ q := (p i).nonneg true |>.trans_eq (hp i)
  have y : b * (2 * D.charge C q P w l j F) ≤ 4*T.card/K*D.charge C q P w l j F := by
    have r : b ≤ 2*T.card/K := h.twice
    simp only [div_eq_mul_inv] at r ⊢
    linarith only [mul_le_mul_of_nonneg_right r (D.charge_nonneg C q P w hq l j F)]
  have g : b * (s.u/20 * G.energy O f) ≤ s.u/20 * G.energy O f :=
    mul_le_of_le_one_left (mul_nonneg (by linarith [s.up]) (G.nonneg _ _)) b1
  have a₁ := (mul_le_mul_of_nonneg_left (le_abs_self
    (dot (H.run l (mark T)) f - T.card * z)) (by norm_num : (0:ℝ) ≤ 2)).trans A
  have b₁ := (mul_le_mul_of_nonneg_left (neg_le_abs
    (dot (H.run l (mark F)) f - F.card * z)) (by norm_num : (0:ℝ) ≤ 2)).trans B
  have t₁ : b * (20*s.β/s.u*F.card) = 20*s.β/s.u*T.card := by rw [mul_left_comm,be]
  have t₂ : b * (F.card * z) = T.card * z := by rw [← mul_assoc,be]
  change 2 * dot (H.run l _) f ≤ s.u/10 * G.energy O f + _
  unfold signal Spatial.expense
  rw [Heat.shift,dot_add,dot_scale,neg_div]
  change 2 * (dot (H.run l (mark T)) f + -b * dot (H.run l (mark F)) f) ≤ _
  change 2 * (dot (H.run l (mark T)) f - T.card*z) ≤ s.u/20*G.energy O f + _ + _ at a₁
  change 2 * -(dot (H.run l (mark F)) f - F.card*z) ≤ s.u/20*G.energy O f + _ + _ at b₁
  simp only [div_eq_mul_inv] at a₁ b₁ g y t₁ t₂ ⊢
  linarith only [a₁,mul_le_mul_of_nonneg_left b₁ b0,g,y,t₁,t₂]

end Placement
end Toth34

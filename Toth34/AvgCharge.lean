module

public import Toth34.ExtraPin

/-! Averaged error over deterministic tests and over the random failure set. -/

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

variable (r : Pace G s p)

theorem charges {l : List I} (j : I)
    (tail : ∀ x, (joint p).E (fun w => G.escape C.edge r.q l s.R w x) ≤ 1/s.u) :
    e.μ.E (fun o => ind (e.ok o) * D.charge C r.q (e.pin o) o.2 l j e.T)
      ≤ e.T.card * (s.ε + 1/s.u) := by
  simp only [Spatial.charge,mul_sum,Law.sum]
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  simp only [mul_add,Law.add]
  apply add_le_add (e.bad j x)
  have t := tail x
  rw [← e.μ_clock (fun w => G.escape C.edge r.q l s.R w x)] at t
  refine le_trans ?_ t
  exact e.μ.mono fun o => mul_le_of_le_one_left (G.escape_nonneg _ r.pos.le _ _ _ _)
    (ind_mem _).2

theorem charges_failure {l : List I} (j : I)
    (tail : ∀ x, (joint p).E (fun w => G.escape C.edge r.q l s.R w x) ≤ 1/s.u) :
    e.μ.E (fun o => ind (e.ok o) * D.charge C r.q (e.pin o) o.2 l j o.1.2)
      ≤ e.K * (s.ε + 1/s.u) := by
  let d (x : X) (o : Outcome I X) :=
    ind (D.bad (C.blocked (e.pin o) o.2 j) x) + G.escape C.edge r.q l s.R o.2 x
  have h (o : Outcome I X) : ind (e.ok o) * D.charge C r.q (e.pin o) o.2 l j o.1.2 =
      ∑ x, ind (x ∈ o.1.2) * (ind (e.ok o) * d x o) := by
    rw [Spatial.charge,mul_sum,← sum_subset (subset_univ o.1.2)
      (f := fun x => ind (x ∈ o.1.2) * (ind (e.ok o) * d x o))
      (by intro x _ hx; simp [hx])]
    exact sum_congr rfl fun x hx => by rw [ind_true hx,one_mul]
  simp_rw [h]
  rw [Law.sum]
  have he : e.K * (s.ε + 1/s.u) =
      ∑ _x : X, (e.K/vol X * s.ε + e.K/vol X * (1/s.u)) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    change _ = vol X * _
    have hv := vol_pos X
    field_simp
  rw [he]
  apply sum_le_sum
  intro x _
  simp only [d,mul_add,Law.add]
  apply add_le_add (e.bad_fail j x)
  have t := mul_le_mul_of_nonneg_left (tail x) (div_pos e.kpos (vol_pos X)).le
  rw [← e.μ_fail (fun w => G.escape C.edge r.q l s.R w x) x] at t
  refine le_trans ?_ t
  exact e.μ.mono fun o => mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (G.escape_nonneg _ r.pos.le _ _ _ _) (ind_mem _).2)
    (ind_mem _).1

theorem expenses {l : List I} (j : I)
    (tail : ∀ x, (joint p).E (fun w => G.escape C.edge r.q l s.R w x) ≤ 1/s.u) :
    e.μ.E (fun o => ind (e.ok o) *
      D.expense C r.q (e.pin o) o.2 l j e.T o.1.2 e.K) ≤ s.error * e.T.card := by
  have h : 0 ≤ 40*s.β/s.u*e.T.card := by
    have := s.bp
    have := s.up
    positivity
  have y (o : Outcome I X) : ind (e.ok o) * D.expense C r.q (e.pin o) o.2 l j e.T o.1.2 e.K =
      ind (e.ok o) * (40*s.β/s.u*e.T.card) +
      2 * (ind (e.ok o) * D.charge C r.q (e.pin o) o.2 l j e.T) +
      (4*e.T.card/e.K) * (ind (e.ok o) * D.charge C r.q (e.pin o) o.2 l j o.1.2) := by
    unfold Spatial.expense; ring
  simp_rw [y,Law.add,Law.const_mul,Law.mul_const]
  have v : 0 ≤ 4*e.T.card/e.K := div_nonneg (by positivity) e.kpos.le
  refine le_trans (add_le_add (add_le_add
    (mul_le_of_le_one_left h (e.μ.prob_mem e.ok).2)
    (mul_le_mul_of_nonneg_left (e.charges r j tail) (by norm_num : (0:ℝ) ≤ 2)))
    (mul_le_mul_of_nonneg_left (e.charges_failure r j tail) v)) ?_
  unfold Horizon.error
  have hk := e.kpos
  exact le_of_eq (by field_simp; ring)

omit [DecidableEq X] [Fintype X] [Nonempty X] in
theorem active_mean {l : List I} (h : G.Sweep C.edge l) :
    (joint p).E (sweepFire l) ≤ G.edges.card * r.q := by
  have b := (joint p).prob_le_sum l.toFinset (fun i w => w i = true)
    (A := fun w => ∃ i ∈ l, w i = true) (by intro w hw; simpa using hw)
  have c (i : I) : (joint p).prob (fun w => w i = true) = r.q := by
    rw [Law.prob,joint_eval p i (fun b => ind (b = true))]
    simp [Law.E,ind,r.law]
  simp_rw [c,sum_const,nsmul_eq_mul] at b
  rw [← h.length]
  exact b.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (List.toFinset_card_le _)) r.pos.le)

end Experiment
end Toth34

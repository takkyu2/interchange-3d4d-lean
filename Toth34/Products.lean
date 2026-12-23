module

public import Toth34.Observe

/-! Images, products and the independent calculation on coordinates. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Readers

namespace Law

variable {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ] (p : Law Ω)

def image (f : Ω → Ψ) : Law Ψ where
  mass y := p.prob fun x => f x = y
  nonneg y := (p.prob_mem _).1
  norm := by
    unfold prob
    rw [← p.sum univ (fun y x => ind (f x = y))]
    have t (x : Ω) : ∑ y, ind (f x = y) = 1 := by simp [ind]
    simp_rw [t,p.const]

theorem image_E (f : Ω → Ψ) (g : Ψ → ℝ) : (p.image f).E g = p.E fun x => g (f x) := by
  change (∑ y, p.E (fun x => ind (f x = y)) * g y) = _
  simp_rw [← p.mul_const]
  rw [← p.sum univ (fun y x => ind (f x = y) * g y)]
  exact p.congr fun x => by simp [ind]

def pair (q : Law Ψ) : Law (Ω × Ψ) where
  mass z := p.mass z.1 * q.mass z.2
  nonneg z := mul_nonneg (p.nonneg _) (q.nonneg _)
  norm := by rw [Fintype.sum_prod_type]; simp [← mul_sum,q.norm,p.norm]

theorem pair_E (q : Law Ψ) (f : Ω × Ψ → ℝ) :
    (p.pair q).E f = p.E (fun x => q.E (fun y => f (x,y))) := by
  simp only [E,pair,Fintype.sum_prod_type,mul_assoc,mul_sum]

@[ext] theorem ext {p q : Law Ω} (h : ∀ x, p.mass x = q.mass x) : p = q := by
  cases p
  cases q
  congr
  funext x
  exact h x

theorem bool_norm (q : Law Bool) : q.mass true + q.mass false = 1 :=
  (Fintype.sum_bool _).symm.trans q.norm

def coin (t : ℝ) : Law Bool where
  mass b := if b then max 0 (min 1 t) else 1 - max 0 (min 1 t)
  nonneg b := by
    cases b
    · exact sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _))
    exact le_max_left _ _
  norm := by simp

theorem coin_true {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : (coin t).mass true = t := by
  simp [coin,min_eq_right ht',max_eq_right ht]

theorem coin_false {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : (coin t).mass false = 1 - t := by
  simp [coin,min_eq_right ht',max_eq_right ht]

end Law

variable {G V : Type*} [DecidableEq G] [Fintype G] [Fintype V]
  (p : G → Law V)

theorem joint_prod (f : G → V → ℝ) :
    (joint p).E (fun w => ∏ i, f i (w i)) = ∏ i, (p i).E (f i) := by
  simp only [Law.E,joint,← prod_mul_distrib,Fintype.prod_sum (κ := fun _ => V)
    (fun i v => (p i).mass v * f i v)]

theorem joint_eval (i : G) (f : V → ℝ) :
    (joint p).E (fun w => f (w i)) = (p i).E f := by
  rw [← joint_refresh p i]
  unfold refresh
  simp

theorem joint_force (i : G) (v : V) (f : (G → V) → ℝ) :
    (joint p).E (fun w => ind (w i = v) * f w) =
      (p i).mass v * (joint p).E (fun w => f (update w i v)) := by
  rw [← joint_refresh p i,← Law.const_mul]
  apply Law.congr
  intro w
  simp [refresh,Law.E,ind]

end Toth34.Readers

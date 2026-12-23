module

/- Adapted from Toth/ReaderLaw.lean in square-interchange-lean (Apache-2.0). -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-! Finite product laws. Refreshing one coordinate leaves the product law invariant. -/

@[expose] public section

namespace Toth34

namespace Readers

open Finset Function Real

noncomputable section

structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  norm : ∑ x, mass x = 1

namespace Law

variable {Ω : Type*} [Fintype Ω] (P : Law Ω)

def E (f : Ω → ℝ) : ℝ := ∑ x, P.mass x * f x

theorem mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : P.E f ≤ P.E g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nonneg x)

theorem congr {f g : Ω → ℝ} (h : ∀ x, f x = g x) : P.E f = P.E g := congrArg P.E (funext h)

@[simp] theorem const (a : ℝ) : P.E (fun _ => a) = a := by
  rw [E,← sum_mul,P.norm,one_mul]

@[simp] theorem add (f g : Ω → ℝ) : P.E (fun x => f x + g x) = P.E f + P.E g := by
  simp only [E,mul_add,sum_add_distrib]

@[simp] theorem sub (f g : Ω → ℝ) : P.E (fun x => f x - g x) = P.E f - P.E g := by
  simp only [E,mul_sub,sum_sub_distrib]

@[simp] theorem neg (f : Ω → ℝ) : P.E (fun x => - f x) = - P.E f := by
  simp only [E,mul_neg,sum_neg_distrib]

theorem mul_const (f : Ω → ℝ) (a : ℝ) : P.E (fun x => f x * a) = P.E f * a := by
  simp only [E,← mul_assoc, sum_mul]

theorem const_mul (a : ℝ) (f : Ω → ℝ) : P.E (fun x => a * f x) = a * P.E f := by
  simp only [E,mul_sum,mul_left_comm a]

theorem sum {I : Type*} (s : Finset I) (f : I → Ω → ℝ) :
    P.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.E (f i) := by
  unfold E
  simp_rw [mul_sum]
  exact sum_comm

theorem pos {f : Ω → ℝ} (h : ∀ x, 0 < f x) : 0 < P.E f := by
  by_cases h0 : ∀ x, P.mass x = 0
  · have hn := P.norm
    simp [h0] at hn
  push Not at h0
  obtain ⟨x,hx⟩ := h0
  exact sum_pos' (fun y _ => mul_nonneg (P.nonneg y) (h y).le)
    ⟨x,mem_univ x,mul_pos (lt_of_le_of_ne (P.nonneg x) hx.symm) (h x)⟩

theorem nonneg_E {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.E f :=
  sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (h x)

end Law

variable {G V : Type*} [Fintype V] [DecidableEq G] (p : G → Law V)

def refresh (i : G) (f : (G → V) → ℝ) (x : G → V) :=
  (p i).E fun a => f (update x i a)

def Ignores {W : Type*} (i : G) (f : (G → V) → W) : Prop :=
  ∀ x a, f (update x i a) = f x

theorem ignores_refresh (i : G) (f : (G → V) → ℝ) : Ignores i (refresh p i f) := by
  intro x a
  simp [refresh]

theorem Ignores.refresh_ne {f : (G → V) → ℝ} {i j : G} (h : Ignores j f) (hne : j ≠ i) :
    Ignores j (refresh p i f) := by
  intro x a
  exact (p i).congr fun b => by rw [update_comm hne, h]

theorem refresh_pos {f : (G → V) → ℝ} (h : ∀ x, 0 < f x) (i : G) (x : G → V) :
    0 < refresh p i f x := (p i).pos fun _ => h _

theorem refresh_const {f : (G → V) → ℝ} {i : G} (h : Ignores i f) : refresh p i f = f := by
  funext x
  simp [refresh,h x]

variable [Fintype G]

def joint : Law (G → V) where
  mass x := ∏ i, (p i).mass (x i)
  nonneg x := prod_nonneg fun i _ => (p i).nonneg _
  norm := by
    rw [← Fintype.prod_sum (κ := fun _ : G => V) (fun i => (p i).mass)]
    simp [Law.norm]

private def reswap (i : G) (x : (G → V) × V) := (update x.1 i x.2, x.1 i)

omit [Fintype V] [Fintype G] in
private theorem reswap_invol (i : G) : Involutive (reswap (V := V) i) := by
  rintro ⟨x,a⟩
  simp [reswap]

theorem joint_balance (i : G) (x : G → V) (a : V) :
    (joint p).mass x * (p i).mass a =
    (joint p).mass (update x i a) * (p i).mass (x i) := by
  have eq : (∏ j ∈ univ.erase i, (p j).mass (update x i a j)) =
      ∏ j ∈ univ.erase i, (p j).mass (x j) := by
    apply prod_congr rfl
    intro j hj
    rw [update_of_ne (mem_erase.mp hj).1]
  change (∏ j, (p j).mass (x j)) * _ = (∏ j, (p j).mass (update x i a j)) * _
  rw [← prod_erase_mul univ _ (mem_univ i),
    ← prod_erase_mul univ (fun j => (p j).mass (update x i a j)) (mem_univ i),
    eq,update_self]
  ring

theorem joint_refresh (i : G) (f : (G → V) → ℝ) :
    (joint p).E (refresh p i f) = (joint p).E f := by
  let F (x : (G → V) × V) := (joint p).mass x.1 * ((p i).mass x.2 * f (update x.1 i x.2))
  let K (x : (G → V) × V) := (joint p).mass x.1 * ((p i).mass x.2 * f x.1)
  have e : ∑ x, F x = ∑ x, K x := by
    apply Fintype.sum_equiv (reswap_invol i).toPerm
    rintro ⟨x,a⟩
    change _ = K (reswap i (x,a))
    simp only [F,K,reswap,← mul_assoc,joint_balance p i x a]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simp only [F,K,← mul_sum,← sum_mul, Law.norm,one_mul] at e
  exact e

theorem ignore_mul (i : G) (f : (G → V) → ℝ) {g : (G → V) → ℝ} (h : Ignores i g) :
    (joint p).E (fun x => f x * g x) = (joint p).E (fun x => refresh p i f x * g x) := by
  rw [← joint_refresh p i (fun x => f x * g x)]
  refine (joint p).congr fun x => ?_
  simp only [refresh,h x,Law.mul_const]

omit [Fintype V] in
theorem ignores_all {W : Type*} {f : (G → V) → W} (h : ∀ i, Ignores i f) (x y : G → V) :
    f x = f y := by
  suffices ∀ s : Finset G, ∀ z, (∀ i ∉ s, z i = y i) → f z = f y from
    this univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z hz
    exact congrArg f (funext fun i => hz i (notMem_empty _))
  | @insert i s _ ih =>
    intro z hz
    rw [← h i z (y i)]
    apply ih
    intro j hj
    by_cases he : j = i
    · simp [he]
    rw [update_of_ne he,hz j (by simp [he,hj])]

end

end Readers
end Toth34

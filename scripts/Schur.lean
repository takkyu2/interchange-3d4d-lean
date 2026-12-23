module

import Toth34.Output
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Independent verification of the Schur-complement and Cramer's-rule form of the
conditioned finite one-point kernel (in row convention). The main proof relies
only on the local harmonic identity and does not import this file.
-/

open Classical Finset Function Matrix Toth34 Toth34.Readers Toth34.Route
namespace SchurCheck
noncomputable section

variable {S I X : Type} [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def part (K : Matrix S S ℝ) (A B : Finset S) : Matrix A B ℝ :=
  K.submatrix Subtype.val Subtype.val

def pad (Q : Finset S) (v : Q → ℝ) (x : S) : ℝ :=
  if h : x ∈ Q then v ⟨x,h⟩ else 0

omit [Fintype S] [DecidableEq S] in
theorem part_vec (K : Matrix S S ℝ) (A B : Finset S) (f : S → ℝ) (x : A) :
    (part K A B *ᵥ (fun y => f y)) x = ∑ y ∈ B, K x y * f y := by
  exact (sum_subtype B (fun _ => Iff.rfl) (fun y => K x y * f y)).symm

theorem pad_vec (K : Matrix S S ℝ) (Q : Finset S) (v : Q → ℝ) (x : Q) :
    (K *ᵥ pad Q v) x = (part K Q Q *ᵥ v) x := by
  have eq : (fun y : Q => pad Q v y) = v := by funext y; simp [pad]
  rw [← show (part K Q Q *ᵥ (fun y : Q => pad Q v y)) x = _ from
    congrArg (fun u => (part K Q Q *ᵥ u) x) eq, part_vec]
  symm
  exact sum_subset (subset_univ Q) fun y _ h => by simp [pad,h]

/-- A positive path to the boundary from each interior point rules out a
nonzero harmonic vector with zero boundary data. -/
theorem regular (K : Matrix S S ℝ) (Q : Finset S) (π : S → S)
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i, ∑ j, K i j = 1)
    (ha : ∀ i, 0 < K i (π i)) (hp : ∀ x ∈ Q, ∃ n, π^[n] x ∉ Q) :
    IsUnit (1 - part K Q Q).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have ht : part K Q Q *ᵥ (u-v) = u-v := by
    have eq := sub_eq_zero.mpr huv
    rw [← mulVec_sub, sub_mulVec, one_mulVec, sub_eq_zero] at eq
    exact eq.symm
  funext x
  let f := pad Q (u-v)
  obtain ⟨a,_,hm⟩ := exists_max_image univ (fun i => |f i|) ⟨x.val,mem_univ _⟩
  have go (i : S) (hi : i ∈ Q) (he : |f i| = |f a|) : |f (π i)| = |f a| := by
    have eq : (K *ᵥ f) i = f i := by
      rw [show (K *ᵥ f) i = _ from pad_vec K Q (u-v) ⟨i,hi⟩,ht]
      simp [f,pad,hi]
    apply (hm _ (mem_univ _)).eq_or_lt.resolve_right
    intro h
    have strict : ∑ j, |K i j * f j| < ∑ j, K i j * |f a| := by
      simp_rw [abs_mul,abs_of_nonneg (hk i _)]
      exact sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (hm j hj) (hk i j))
        ⟨π i,mem_univ _,mul_lt_mul_of_pos_left h (ha i)⟩
    rw [← sum_mul,hs,one_mul] at strict
    have low : |(K *ᵥ f) i| ≤ ∑ j, |K i j * f j| := abs_sum_le_sum_abs _ _
    rw [eq,he] at low
    exact (not_lt_of_ge low) strict
  have z (i : S) (n : ℕ) (e : π^[n] i ∉ Q) (he : |f i| = |f a|) : |f a| = 0 := by
    induction n generalizing i with
    | zero => simpa [f,pad,show i ∉ Q from e] using he.symm
    | succ n ih =>
      by_cases hi : i ∈ Q
      · exact ih (π i) e (go i hi he)
      simpa [f,pad,hi] using he.symm
  have hzero : |f a| = 0 := by
    by_cases ha : a ∈ Q
    · obtain ⟨n,hn⟩ := hp a ha
      exact z a n hn rfl
    simp [f,pad,ha]
  have hy := (hm x (mem_univ _)).trans hzero.le
  simpa [f,pad,sub_eq_zero] using hy

def kernel (K : Matrix S S ℝ) (P Q : Finset S) : Matrix P P ℝ :=
  part K P P + part K P Q * (1 - part K Q Q)⁻¹ * part K Q P

theorem eliminate (K : Matrix S S ℝ) (P Q : Finset S) (hd : Disjoint P Q)
    (f g : S → ℝ) (hg : g = K *ᵥ f)
    (hi : ∀ i ∈ Q, f i = g i) (ho : ∀ i ∉ P ∪ Q, f i = 0)
    (hr : IsUnit (1 - part K Q Q).det) :
    let r := fun i : P => f i
    let u := fun i : Q => f i
    (fun i : P => g i) = kernel K P Q *ᵥ r ∧
      (1 - part K Q Q).det • u = (1 - part K Q Q).cramer (part K Q P *ᵥ r) := by
  intro r u
  have eq (A : Finset S) :
      (fun i : A => g i) = part K A P *ᵥ r + part K A Q *ᵥ u := by
    funext i
    simp only [r,u,hg,Pi.add_apply,part_vec,← sum_union hd]
    exact (sum_subset (subset_univ _) fun j _ h => by rw [ho j h,mul_zero]).symm
  have e : (1 - part K Q Q) *ᵥ u = part K Q P *ᵥ r := by
    rw [sub_mulVec,one_mulVec,sub_eq_iff_eq_add]
    exact (funext (fun i : Q => hi i i.property)).trans (eq Q)
  have v : u = (1 - part K Q Q)⁻¹ *ᵥ (part K Q P *ᵥ r) := by
    rw [← e,mulVec_mulVec,nonsing_inv_mul _ hr,one_mulVec]
  constructor
  · rw [eq P,v,kernel,add_mulVec,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]
  rw [v,det_smul_inv_mulVec_eq_cramer _ _ hr]

variable (C : Circuit I X) (p : I → Law Bool) (P : Finset (I × X)) (ω : I → Bool)

/-- The original prior at a free gate, and the forced crossing elsewhere.
Values on the internal cycles themselves will be discarded. -/
def step : Matrix (I × X) (I × X) ℝ := fun i j =>
  let t := (C.heat p P ω).t i.1
  (1-t) * ind ((C.next i.1,i.2) = j) +
    t * ind ((C.next i.1,Equiv.swap (C.edge i.1).x (C.edge i.1).y i.2) = j)

theorem step_apply (f : I × X → ℝ) (i : I) (x : X) :
    (step C p P ω *ᵥ f) (i,x) =
      (C.heat p P ω).step i (fun y => f (C.next i,y)) x := by
  simp [mulVec,dotProduct,step,add_mul,sum_add_distrib,ind,
    mul_ite,ite_mul,Heat.step,Bond.mix]
  exact Or.inl rfl

theorem weights (i j : I × X) : 0 ≤ step C p P ω i j := by
  have a := (C.heat p P ω).valid i.1
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr a.2) (ind_mem _).1)
    (mul_nonneg a.1 (ind_mem _).1)

theorem total (i : I × X) : ∑ j, step C p P ω i j = 1 := by
  simp [step,ind,sum_add_distrib,mul_ite]

theorem supported (h : 0 < (joint p).mass ω) (z : I × X) :
    0 < step C p P ω z (C.perm ω z) := by
  obtain ⟨i,x⟩ := z
  have nz : (p i).mass (ω i) ≠ 0 :=
    prod_ne_zero_iff.mp h.ne' i (mem_univ _)
  have a := lt_of_le_of_ne ((p i).nonneg (ω i)) (Ne.symm nz)
  have t := (C.heat p P ω).valid i
  let y := Equiv.swap (C.edge i).x (C.edge i).y x
  cases e : ω i with
  | false =>
    rw [e] at a
    have b : 0 < 1 - (C.heat p P ω).t i := by
      simp only [Circuit.heat,e,ind]
      split
      · linarith [(p i).bool_norm]
      norm_num
    change 0 < (1 - (C.heat p P ω).t i) * ind ((C.next i,x) = C.perm ω (i,x)) +
      (C.heat p P ω).t i * ind ((C.next i,y) = C.perm ω (i,x))
    rw [ind_true (by simp [Circuit.action,e] : (C.next i,x) = C.perm ω (i,x)),mul_one]
    exact add_pos_of_pos_of_nonneg b (mul_nonneg t.1 (ind_mem _).1)
  | true =>
    rw [e] at a
    have b : 0 < (C.heat p P ω).t i := by
      simp only [Circuit.heat,e,ind]
      split
      · exact a
      norm_num
    change 0 < (1 - (C.heat p P ω).t i) * ind ((C.next i,x) = C.perm ω (i,x)) +
      (C.heat p P ω).t i * ind ((C.next i,y) = C.perm ω (i,x))
    rw [ind_true (by simp [Circuit.action,e,y] : (C.next i,y) = C.perm ω (i,x)),mul_one]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2) (ind_mem _).1) b

/-- The internal wires left after pinning and exposure. -/
def inner : Finset (I × X) := univ \ (P ∪ C.exposed P ω)

theorem invertible (h : 0 < (joint p).mass ω) :
    IsUnit (1 - part (step C p P ω) (inner C P ω) (inner C P ω)).det := by
  apply regular _ _ (C.perm ω) (weights C p P ω) (total C p P ω) (supported C p P ω h)
  intro x hx
  have live := not_not.mp (mt mem_dead.mpr
    (not_or.mp (mt mem_union.mpr (mem_sdiff.mp hx).2)).2)
  obtain ⟨n,hn⟩ := live
  exact ⟨n+1,fun ht => (mem_sdiff.mp ht).2 (mem_union_left _ hn)⟩

def start (B : Finset (I × X)) (z : I × X) := C.before p P B ω z.1 z.2
def finish (B : Finset (I × X)) (z : I × X) := C.after p P B ω z.1 z.2

theorem harmonic (B : Finset (I × X)) :
    finish C p P ω B = step C p P ω *ᵥ start C p P ω B := by
  funext ⟨i,x⟩
  rw [step_apply,finish,C.harmonic]
  rfl

theorem boundary (B : Finset (I × X)) (x : I × X) (hx : x ∉ P ∪ inner C P ω) :
    start C p P ω B x = 0 := by
  obtain ⟨hp,hq⟩ := not_or.mp (mt mem_union.mpr hx)
  have hd : x ∈ C.exposed P ω := by
    by_contra ht
    exact hq (mem_sdiff.mpr ⟨mem_univ _,mt mem_union.mp (not_or.mpr ⟨hp,ht⟩)⟩)
  unfold start Circuit.before
  have z : (joint p).cond (C.exposed P) ω (fun _ => 0) = 0 := by
    simp [Law.cond]
  refine Eq.trans (Law.cond_congr _ _ _ ?_) z
  intro w hw
  rw [← hw] at hd
  change Circuit.payoff B (arrival (C.perm w) P x) = 0
  rw [arrival,ite_eq_right hp,exit_none.mpr (mem_dead.mp hd)]
  simp [Circuit.payoff,ind]

/-- Row form of the Schur complement, together with Cramer's rule on the
interior. The start and finish values are conditional expectations of
the *same* random permutation up to its next pin. -/
theorem conditional_kernel (h : 0 < (joint p).mass ω) (B : Finset (I × X)) :
    let K := step C p P ω
    let Q := inner C P ω
    let b : P → ℝ := fun i => ind (i.val ∈ B)
    let v : Q → ℝ := fun i => start C p P ω B i
    let A := 1 - part K Q Q
    A.det ≠ 0 ∧
    (fun i : P => finish C p P ω B i) =
      (part K P P + part K P Q * A⁻¹ * part K Q P) *ᵥ b ∧
    A.det • v = A.cramer (part K Q P *ᵥ b) := by
  intro K Q b v A
  have d : Disjoint P Q := disjoint_left.mpr fun _ ha hb =>
    (mem_sdiff.mp hb).2 (mem_union_left _ ha)
  have r := invertible C p P ω h
  refine ⟨r.ne_zero,?_⟩
  have eq : b = (fun i : P => start C p P ω B i) := by
    funext i
    exact (C.pin_value p P B ω h (i := i.val.1) (x := i.val.2) i.property).symm
  rw [eq]
  refine eliminate K P Q d _ _ (harmonic C p P ω B) ?_ (boundary C p P ω B) r
  intro i hi
  have hn : i ∉ P := fun t => disjoint_left.mp d t hi
  simp only [start,finish,Circuit.before,Circuit.after,Prod.mk.eta,arrival,ite_eq_right hn]

set_option pp.fullNames true
#print axioms conditional_kernel

end
end SchurCheck

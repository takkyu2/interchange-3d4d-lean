module

public import Toth34.RandomTest

/-! Void probabilities determine the law. Independent superposition and injection of pins. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Readers

open Ports

variable {S X : Type*} [DecidableEq S] [Fintype S] [DecidableEq X] [Fintype X]

theorem marks_void (q : S → Law Bool) (A : Finset S) :
    (marks q).prob (Disjoint A) = ∏ x ∈ A, (q x).mass false := by
  let f (i : S) (v : Bool) := if i ∈ A then ind (v = false) else 1
  have eq (r : S → Bool) : ind (Disjoint A (selected r)) = ∏ i, f i (r i) := by
    have h : Disjoint A (selected r) ↔ ∀ i ∈ A, r i = false := by
      simp [disjoint_left]
    rw [h,← ind_forall]
    exact (prod_congr rfl fun i hi => (ite_eq_left hi).symm :
      (∏ i ∈ A, ind (r i = false)) = ∏ i ∈ A, f i (r i)).trans
      (prod_subset (subset_univ _) fun i _ hi => ite_eq_right hi)
  rw [Law.prob,marks_E]
  simp_rw [eq]
  rw [joint_prod]
  symm
  have ee (i : S) (hi : i ∈ A) : (q i).mass false = (q i).E (f i) := by
    simp [f,hi,Law.E,ind]
  exact (prod_congr rfl ee).trans (prod_subset (subset_univ _) fun i _ hi =>
    by simp [f,hi])

theorem marks_force (q : S → Law Bool) (x : S) (f : Finset S → ℝ) :
    (marks q).E (fun R => ind (x ∈ R) * f R) =
      (q x).mass true * (marks q).E (fun R => f (insert x R)) := by
  have h (r : S → Bool) : selected (update r x true) = insert x (selected r) := by
    ext i
    by_cases e : i = x
    · simp [e]
    simp [e]
  simp_rw [marks_E,selected_iff]
  rw [joint_force q x true (fun r => f (selected r))]
  simp_rw [h]

theorem marks_mem (q : S → Law Bool) (x : S) :
    (marks q).prob (fun R => x ∈ R) = (q x).mass true := by
  simpa [Law.prob] using marks_force q x (fun _ => 1)

theorem void_ext {μ ν : Law (Finset S)} (h : ∀ A, μ.prob (Disjoint A) = ν.prob (Disjoint A)) :
    μ = ν := by
  have f (p : Law (Finset S)) (A : Finset S) :
      p.prob (Disjoint (univ \ A)) = ∑ T ∈ A.powerset, p.mass T := by
    have e : A.powerset = univ.filter fun T => Disjoint (univ \ A) T := by
      ext T
      simp only [mem_powerset,mem_filter,mem_univ,true_and,disjoint_right,mem_sdiff,
        true_and,not_not,subset_iff]
    rw [e,sum_filter]
    exact sum_congr rfl fun i _ => by by_cases hi : Disjoint (univ \ A) i <;> simp [hi]
  apply Law.ext
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have e := h (univ \ T)
    have ht := mem_powerset.mpr (Subset.refl T)
    rw [f,f,← sum_erase_add _ _ ht,← sum_erase_add _ ν.mass ht] at e
    have he : ∑ U ∈ T.powerset.erase T, μ.mass U = ∑ U ∈ T.powerset.erase T, ν.mass U := by
      apply sum_congr rfl
      intro U hU
      obtain ⟨hn,hu⟩ := mem_erase.mp hU
      exact ih _ ⟨mem_powerset.mp hu,fun hr => hn (Subset.antisymm (mem_powerset.mp hu) hr)⟩
    rw [he] at e
    exact add_left_cancel e

def Law.union (p q : Law (Finset S)) : Law (Finset S) :=
  (p.pair q).image (fun z => z.1 ∪ z.2)

theorem Law.union_E (p q : Law (Finset S)) (f : Finset S → ℝ) :
    (p.union q).E f = p.E fun U => q.E fun V => f (U ∪ V) := by
  rw [union,image_E,pair_E]

theorem marks_union (p q r : S → Law Bool)
    (h : ∀ x, (p x).mass false * (q x).mass false = (r x).mass false) :
    (marks p).union (marks q) = marks r := by
  apply void_ext
  intro A
  rw [marks_void,Law.prob,Law.union_E]
  simp_rw [disjoint_union_right,ind_and,Law.const_mul,Law.mul_const]
  change (marks p).prob (Disjoint A) * (marks q).prob (Disjoint A) = _
  rw [marks_void,marks_void,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => h i

theorem marks_image (p : X → Law Bool) (q : S → Law Bool) (f : X → S)
    (hf : Injective f) (hp : ∀ x, (q (f x)).mass false = (p x).mass false)
    (hn : ∀ y, y ∉ Set.range f → (q y).mass false = 1) :
    (marks p).image (Finset.image f) = marks q := by
  apply void_ext
  intro A
  let B := A.preimage f hf.injOn
  have e (U : Finset X) : Disjoint A (U.image f) ↔ Disjoint B U := by
    simp [disjoint_right,B]
  rw [marks_void,Law.prob,Law.image_E]
  simp_rw [e]
  change (marks p).prob (Disjoint B) = _
  rw [marks_void,← prod_preimage f A hf.injOn (fun y => (q y).mass false) (fun y _ => hn y)]
  exact prod_congr rfl fun i _ => (hp i).symm

def chooseSet (X : Type*) [DecidableEq X] [Fintype X] (t : ℝ) : Law (Finset X) :=
  marks fun _ => Law.coin t

theorem choose_void {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (A : Finset X) :
    (chooseSet X t).prob (Disjoint A) = (1 - t)^A.card := by
  simp [chooseSet,marks_void,Law.coin_false ht ht']

theorem choose_mem {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x : X) :
    (chooseSet X t).prob (fun A => x ∈ A) = t := by
  simp [chooseSet,marks_mem,Law.coin_true ht ht']

theorem choose_force {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x : X) (f : Finset X → ℝ) :
    (chooseSet X t).E (fun U => ind (x ∈ U) * f U) =
      t * (chooseSet X t).E (fun U => f (insert x U)) := by
  simp only [chooseSet,marks_force,Law.coin_true ht ht']

end Toth34.Readers

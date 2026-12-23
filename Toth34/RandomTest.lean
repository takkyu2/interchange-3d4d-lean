module

public import Toth34.Ports
public import Toth34.Products

/-! Random pins are switches in the same experiment, before taking the power. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers Ports Route

namespace Route

variable {S : Type*} [DecidableEq S] [Fintype S] {P Q T : Finset S} {π : Equiv.Perm S}

omit [DecidableEq S] in
theorem dead_anti (h : P ⊆ Q) : dead π Q ⊆ dead π P := by
  intro x hx
  apply mem_dead.mpr
  rintro ⟨n,hn⟩
  exact mem_dead.mp hx ⟨n,h hn⟩

theorem dead_iterate (π : Equiv.Perm S) (P : Finset S) (x : S) (n : ℕ) :
    π^[n] x ∈ dead π P ↔ x ∈ dead π P := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',dead_closed,ih]

theorem avoid_success {x : S} (hx : x ∈ T) (hd : x ∈ dead π (P ∪ Q)) :
    Route.exit π (P ∪ T ∪ Q) x ∈ (T \ Q).image some := by
  have h := pin_live π (mem_union_left Q (mem_union_right P hx))
  rw [Route.exit,ite_eq_left h]
  let y := π^[lag π (P ∪ T ∪ Q) x] (π x)
  have hdy : y ∈ dead π (P ∪ Q) := (dead_iterate _ _ _ _).mpr ((dead_closed _ _ _).mpr hd)
  have he : y ∉ P ∪ Q := fun hy => disjoint_left.mp (dead_disjoint π _) hy hdy
  have hp : y ∈ P ∪ T ∪ Q := h.mem
  have hn := not_or.mp (mt mem_union.mpr he)
  exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨(mem_union.mp
    ((mem_union.mp hp).resolve_right hn.2)).resolve_left hn.1,hn.2⟩,rfl⟩

end Route

namespace Readers

variable {S : Type*} [Fintype S] [DecidableEq S]

def marks (q : S → Law Bool) : Law (Finset S) := (joint q).image selected

theorem marks_E (q : S → Law Bool) (f : Finset S → ℝ) :
    (marks q).E f = (joint q).E (fun r => f (selected r)) :=
  Law.image_E _ _ _

end Readers

namespace Wiring

variable {G S : Type*} [DecidableEq S] [DecidableEq G] [Fintype S] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool) (q : S → Law Bool) (E T : Finset S)

def testMean (M : Law (Finset S)) : ℝ :=
  (∑ x ∈ T, M.E fun R => (joint p).prob fun w => c.hits (E ∪ T ∪ R) T w x) / T.card

def miss (M : Law (Finset S)) : ℝ :=
  M.E fun R => (joint p).prob fun w => T ⊆ dead (c.perm w) (E ∪ R)

theorem random_power : c.miss p E T (marks q) ≤ (c.testMean p E T (marks q)) ^ T.card := by
  let P := E ∪ T
  let H := (joint (Sum.elim p q))
  have ht : T.image core ⊆ cuts P := (image_subset_image
    (show T ⊆ P from subset_union_right)).trans subset_union_left
  have hc : (T.image core).card = T.card := card_image_of_injective _ Sum.inl_injective
  have h := (attach c).power_test (cuts P) (Sum.elim p q) ht (T.image core)
  rw [hc,sum_image (show Set.InjOn (@core S) ↑T from Sum.inl_injective.injOn)] at h
  have a : c.miss p E T (marks q) ≤ H.prob
      (fun w => ∀ x ∈ T.image core, (attach c).hits (cuts P) (T.image core) w x) := by
    unfold miss Law.prob
    rw [marks_E,← split_joint p q
      (fun w r => ind (T ⊆ dead (c.perm w) (E ∪ selected r)))]
    apply Law.mono
    intro w
    apply ind_mono
    intro he y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    apply (hits_iff c _ _ (show x ∈ P from mem_union_right E hx)).mpr
    exact avoid_success hx (he hx)
  refine (a.trans h).trans (pow_le_pow_left₀ (div_nonneg
    (sum_nonneg fun _ _ => (Law.prob_mem _ _).1) (Nat.cast_nonneg _)) ?_ _)
  unfold testMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x hx
  unfold Law.prob
  rw [marks_E,← split_joint p q
    (fun w r => ind (c.hits (E ∪ T ∪ selected r) T w x))]
  apply Law.mono
  intro w
  apply ind_mono
  intro he
  exact image_subset_image sdiff_subset ((hits_iff c _ _ (show x ∈ P from mem_union_right E hx)).mp he)

end Wiring
end Toth34

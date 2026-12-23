module

public import Toth34.Scheme
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Unweighted simultaneous pin tests. Nothing here conditions away a loop. -/

@[expose] public section
noncomputable section

open Classical Finset Function Real Filter Topology
namespace Toth34

open Readers Route

def ind (A : Prop) : ℝ := if A then 1 else 0

theorem ind_mem (A : Prop) : 0 ≤ ind A ∧ ind A ≤ 1 := by
  unfold ind
  split <;> simp

theorem ind_mono {A B : Prop} (h : A → B) : ind A ≤ ind B := by
  unfold ind
  split <;> split <;> simp_all

def Readers.Law.prob {Ω : Type*} [Fintype Ω] (p : Law Ω) (A : Ω → Prop) : ℝ :=
  p.E fun w => ind (A w)

theorem Readers.Law.prob_mem {Ω : Type*} [Fintype Ω] (p : Law Ω) (A : Ω → Prop) :
    0 ≤ p.prob A ∧ p.prob A ≤ 1 :=
  ⟨p.nonneg_E fun w => (ind_mem (A w)).1,
    (p.mono (g := fun _ => 1) (fun w => (ind_mem (A w)).2)).trans_eq (p.const 1)⟩

theorem ind_forall {ι : Type*} (T : Finset ι) (A : ι → Prop) :
    (∏ i ∈ T, ind (A i)) = ind (∀ i ∈ T, A i) := by
  by_cases h : ∀ i ∈ T, A i
  · rw [show ind (∀ i ∈ T, A i) = 1 from ite_eq_left h]
    exact prod_eq_one fun i hi => by rw [ind,ite_eq_left (h i hi)]
  rw [show ind (∀ i ∈ T, A i) = 0 from ite_eq_right h]
  push Not at h
  obtain ⟨i,hi,ha⟩ := h
  exact prod_eq_zero hi (by rw [ind,ite_eq_right ha])

theorem prod_mean {ι : Type*} (T : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ T, 0 ≤ a i) :
    (∏ i ∈ T, a i) ≤ ((∑ i ∈ T, a i) / T.card)^T.card := by
  by_cases ne : T.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ne]
  have hc : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr ne
  by_cases h : ∀ i ∈ T, 0 < a i
  case neg =>
    push Not at h
    obtain ⟨i,hi,ht⟩ := h
    rw [prod_eq_zero hi (le_antisymm ht (ha i hi))]
    exact pow_nonneg (div_nonneg (sum_nonneg ha) hc.le) _
  let m := (∑ i ∈ T, a i) / T.card
  have hm : 0 < m := div_pos (sum_pos h ne) hc
  apply (log_le_log_iff (prod_pos h) (pow_pos hm _)).mp
  rw [log_prod (fun i hi => (h i hi).ne'), log_pow]
  have b := Finset.sum_le_sum (s := T)
    (fun i hi => log_le_sub_one_of_pos (div_pos (h i hi) hm))
  have e (i : ι) (hi : i ∈ T) : log (a i / m) = log (a i) - log m :=
    log_div (h i hi).ne' hm.ne'
  rw [sum_congr rfl e, sum_sub_distrib, sum_sub_distrib,← show (∑ i ∈ T, a i) / m = ∑ i ∈ T, a i / m by simp [div_eq_mul_inv,sum_mul],sum_const,
    sum_const, nsmul_eq_mul,nsmul_eq_mul,mul_one] at b
  have v : (∑ i ∈ T, a i) / m = T.card := (div_eq_iff hm.ne').mpr
    (mul_div_cancel₀ _ hc.ne').symm
  rw [v,sub_self,sub_nonpos] at b
  exact b

namespace Wiring

variable {G S : Type*} [DecidableEq G] [DecidableEq S] [Fintype G] [Fintype S]
  (c : Wiring S G) (P : Finset S) (p : G → Law Bool) {T : Finset S}

theorem common_product (ht : T ⊆ P) (b : Option S → ℝ) (hb : ∀ z, 0 ≤ b z) :
    (joint p).E (fun w => ∏ i ∈ T, b (Route.exit (c.perm w) P i)) ≤
      ∏ i ∈ T, (joint p).E (fun w => b (Route.exit (c.perm w) P i)) := by
  let a := fun i => (joint p).E fun w => b (Route.exit (c.perm w) P i)
  have t : Tendsto (fun r : ℝ => ∏ i ∈ T, (a i + r)) (𝓝[>] 0) (𝓝 (∏ i ∈ T, a i)) := by
    have h : Continuous (fun r : ℝ => ∏ i ∈ T, (a i + r)) :=
      continuous_finsetProd _ fun i _ => continuous_const.add continuous_id
    simpa using h.continuousWithinAt (s := Set.Ioi 0) (x := 0)
      |>.tendsto
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : ∀ z, 0 < b z + r := fun z => add_pos_of_nonneg_of_pos (hb z) hr
  have e := c.positive_product P p ht (fun z => b z + r) hp
  simp only [Law.add,Law.const] at e
  apply le_trans _ e
  apply Law.mono
  intro w
  exact Finset.prod_le_prod₀ (fun _ _ => hb _) (fun _ _ => le_add_of_nonneg_right (le_of_lt hr))

/-- The pin immediately after i is in the common set B. -/
def hits (B : Finset S) (w : G → Bool) (i : S) : Prop :=
  Route.exit (c.perm w) P i ∈ B.image some

theorem simultaneous (ht : T ⊆ P) (B : Finset S) :
    (joint p).prob (fun w => ∀ i ∈ T, c.hits P B w i) ≤
      ∏ i ∈ T, (joint p).prob (fun w => c.hits P B w i) := by
  have b := c.common_product P p ht (fun z => ind (z ∈ B.image some))
    (fun z => (ind_mem _).1)
  simpa only [hits,Law.prob,ind_forall] using b

theorem power_test (ht : T ⊆ P) (B : Finset S) :
    (joint p).prob (fun w => ∀ i ∈ T, c.hits P B w i) ≤
      ((∑ i ∈ T, (joint p).prob (fun w => c.hits P B w i)) / T.card)^T.card :=
  (c.simultaneous P p ht B).trans
    (prod_mean _ _ (fun _ _ => (Law.prob_mem _ _).1))

end Wiring
end Toth34

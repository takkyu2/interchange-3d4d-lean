module

public import Toth34.Continuity

/-! A first moment bound on the untouched mass gives a pair probability. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers Route

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  [Nonempty X]

theorem sum_ind {Y : Type*} [Fintype Y] (S : Finset Y) :
    (∑ y, ind (y ∈ S)) = S.card := by
  have e : S = univ.filter (fun y => y ∈ S) := by ext; simp
  calc
    _ = ∑ y ∈ univ.filter (fun y => y ∈ S), (1 : ℝ) := by
      rw [sum_filter]
      exact sum_congr rfl fun i _ => by by_cases h : i ∈ S <;> simp [h]
    _ = _ := by rw [← e]; simp

namespace Deck

variable (D : Deck I X) (a : Levels)

def z (R : Finset (I × X)) (w : I → Bool) : ℝ :=
  ((slice D.first (D.openSet R w)).card : ℝ) / vol X

def companions (w : I → Bool) (x : X) : Finset X :=
  univ.filter fun y => ∃ n : ℕ, (D.c.perm w)^[n] (D.first,x) = (D.first,y)

def paired (w : I → Bool) : ℝ :=
  (∑ x, ((D.companions w x).card : ℝ)) / vol X ^ 2

theorem expected_z (h : D.q a a.N₀ < a.δ/8) :
    (pinLaw X D.first a.N₀).E (fun R => D.clock.E (D.z R)) ≤ 1 / 2 := by
  let M := pinLaw X D.first a.N₀
  have e : M.E (fun R => D.clock.E (D.z R)) ≤ a.δ + D.q a a.N₀ := by
    rw [q,← M.const a.δ,← M.add]
    apply M.mono
    intro R
    rw [Law.prob,← D.clock.const a.δ,← D.clock.add]
    apply D.clock.mono
    intro w
    by_cases hg : D.Good a R w
    · simp only [hg,not_true_eq_false,ind_false,not_false_eq_true,add_zero]
      exact (div_le_iff₀ (vol_pos _)).mpr hg
    rw [ind_true hg]
    have u : D.z R w ≤ 1 := by
      unfold z
      rw [div_le_iff₀ (vol_pos _),one_mul,vol]
      exact Nat.cast_le.mpr (card_le_univ _)
    linarith [a.pos]
  exact e.trans (by linarith [a.small,a.lt])

theorem contact {N : ℝ} (hn : 0 ≤ N) (hv : N ≤ vol X) (w : I → Bool) (x : X) :
    (pinLaw X D.first N).prob
        (fun R => x ∉ slice D.first (D.openSet R w)) ≤
      (D.companions w x).card * (N / vol X) := by
  rw [Law.prob,pin_E]
  have h := choose_mem (X := X) (div_nonneg hn (vol_pos X).le)
    ((div_le_iff₀ (vol_pos X)).mpr (by simpa using hv : N ≤ 1 * vol X))
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (le_of_eq (sum_congr rfl (fun y _ => h y)))
  apply Law.prob_le_sum
  intro T ht
  rw [in_slice,openSet,mem_dead,not_not] at ht
  obtain ⟨n,hn'⟩ := ht
  obtain ⟨y,hy,he⟩ := mem_image.mp hn'
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,n+1,he.symm⟩,hy⟩

theorem hit_fraction (w : I → Bool) (R : Finset (I × X)) :
    (uniform X).E (fun x => ind (x ∉ slice D.first (D.openSet R w))) = 1 - D.z R w := by
  let Z := slice D.first (D.openSet R w)
  have h (x : X) : ind (x ∉ Z) = 1 - ind (x ∈ Z) := by
    by_cases t : x ∈ Z <;> simp [t]
  change (uniform X).E (fun x => ind (x ∉ Z)) = _
  simp_rw [h,Law.sub,Law.const]
  rw [uniform_E,sum_ind]
  rfl

theorem paired_le {N : ℝ} (hn : 0 ≤ N) (hv : N ≤ vol X) (w : I → Bool) :
    (pinLaw X D.first N).E (fun R => 1 - D.z R w) ≤ N * D.paired w := by
  simp_rw [← D.hit_fraction w]
  rw [Law.swap]
  refine (Law.mono _ (fun x => D.contact hn hv w x)).trans_eq ?_
  rw [uniform_E,← sum_mul,paired]
  ring

/-- The finite reduction used for every mesh. -/
theorem pair_bound (sp : Finset X → Prop)
    (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (few : FewExceptions a sp) (one : D.OnePoint a sp)
    (hv : a.N₀ ≤ vol X) : (1/2) / a.N₀ ≤ D.clock.E D.paired := by
  have h := D.expected_z a (D.continuation a sp size few one hv)
  rw [Law.swap] at h
  have e := D.clock.mono (D.paired_le a.N_pos.le hv)
  simp only [Law.sub,Law.const,Law.const_mul] at e
  rw [div_le_iff₀ a.N_pos,mul_comm]
  linarith

end Deck
end Toth34

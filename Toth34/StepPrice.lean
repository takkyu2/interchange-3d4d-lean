module

public import Toth34.ExpBase
import Mathlib.Tactic.Linarith

/-! Compare the log increments of a reader acting alone with the increments
when coordinates seen by earlier readers are skipped. The density W need
only be unchanged on a shared coordinate. -/

@[expose] public section
noncomputable section
open Classical Finset Function Real
namespace Toth34.Readers

variable {G V : Type*} [DecidableEq G] [Fintype G] [Fintype V]
  (p : G → Law V) {A B P : Record G V} {f W H : (G → V) → ℝ}

/-- Conditional likelihood ratio of the new versus the old record. -/
def factor (f : (G → V) → ℝ) (A B : Record G V) (x : G → V) :=
  price p f B x / price p f A x

theorem factor_pos (hf : ∀ x, 0 < f x) (A B : Record G V) (x : G → V) :
    0 < factor p f A B x :=
  div_pos (price_pos p hf _ _) (price_pos p hf _ _)

theorem factor_same (hf : ∀ x, 0 < f x) {x : G → V} (he : B x = A x) :
    factor p f A B x = 1 := by
  have e : price p f B x = price p f A x := by simp [price,he]
  rw [factor,e,div_self (price_pos p hf _ _).ne']

theorem refresh_factor (hf : ∀ x, 0 < f x) (h : Step A B)
    {x : G → V} {i : G} (hi : fresh A B i x) :
    refresh p i (factor p f A B) x = 1 := by
  have he : refresh p i (price p f B) x = price p f A x := price_step p h f hi
  unfold refresh at *
  simp only [factor,price_recorded p f h.left x i hi.2, div_eq_mul_inv, Law.mul_const,
    he, mul_inv_cancel₀ (price_pos p hf _ _).ne']

/-- The multiplier is frozen only on the event that i is read for the first time. -/
theorem step_fair (hf : ∀ x, 0 < f x) (h : Step A B) (m : (G → V) → ℝ)
    (hm : ∀ x i, fresh A B i x → ∀ v, m (update x i v) = m x) :
    (joint p).E (fun x => m x * (factor p f A B x - 1)) = 0 := by
  rw [step_sum p h (u := fun x => m x * (factor p f A B x - 1))
    (by intro x hx; simp [factor_same p hf hx])]
  apply sum_eq_zero
  intro i _
  rw [← joint_refresh p i, ← Law.const (joint p) 0]
  apply Law.congr
  intro x
  by_cases hi : fresh A B i x
  · have t := refresh_factor p hf h hi
    unfold refresh at *
    simp only [h.fresh_iff x i, hi, ↓reduceIte,hm x i hi, Law.const_mul,Law.sub,Law.const,t,
      sub_self,mul_zero]
  · simp [refresh,h.fresh_iff x i,hi]

def skip (P A B : Record G V) (x : G → V) : Prop :=
  B x ⊆ P x ∪ A x

omit [Fintype G] [Fintype V] in
theorem skip_fresh (h : Step A B) {x : G → V} {i : G} (hi : fresh A B i x) :
    skip P A B x ↔ i ∈ P x := by
  rw [skip,h.single _ _ hi.1 hi.2,insert_subset_iff,mem_union]
  simp [hi.2]

omit [Fintype G] [Fintype V] in
theorem skip_update (h : Step A B) (hp : Stable P)
    {x : G → V} {i : G} (hi : fresh A B i x) (v : V) :
    skip P A B (update x i v) ↔ skip P A B x := by
  rw [skip_fresh h ((h.fresh_iff x i v).mpr hi),skip_fresh h hi,hp.hit]

def gain (f : (G → V) → ℝ) (P A B : Record G V) (x : G → V) :=
  if skip P A B x then 1 else factor p f A B x

theorem gain_pos (hf : ∀ x, 0 < f x) (P A B : Record G V) (x : G → V) :
    0 < gain p f P A B x := by
  unfold gain
  split
  · exact one_pos
  exact factor_pos p hf _ _ _

theorem gain_recorded (h : Step A B) (hp : Stable P) :
    Recorded (combine P B) (gain p f P A B) := by
  intro x i hi v
  simp only [combine,mem_union,not_or] at hi
  have ha := mt (@h.mono x i) hi.2
  have e : skip P A B (update x i v) = skip P A B x := by
    unfold skip
    rw [hp x i hi.1,h.right x i hi.2,h.left x i ha]
  simp only [gain, e, factor, price_recorded p f h.right x i hi.2,price_recorded p f h.left x i ha]

theorem gain_mean (hf : ∀ x, 0 < f x) (h : Step A B) (hp : Stable P)
    (hr : Recorded (combine P A) H) :
    (joint p).E (fun x => H x * gain p f P A B x) = (joint p).E H := by
  let m := fun x => if skip P A B x then 0 else H x
  have hm : ∀ x i, fresh A B i x → ∀ v, m (update x i v) = m x := by
    intro x i hi v
    simp only [m,skip_update h hp hi,skip_fresh h hi]
    split
    · rfl
    rename_i hn
    rw [hr x i (by simp [combine,hn,hi.2])]
  have b := step_fair p hf h m hm
  rw [← sub_eq_zero, ← Law.sub,← b]
  apply Law.congr
  intro x
  simp only [gain,m]
  split <;> ring

theorem gain_log (hf : ∀ x, 0 < f x) (h : Step A B) (hp : Stable P)
    (hw : ∀ x, 0 ≤ W x)
    (shared : ∀ x i, i ∈ P x → i ∈ B x → ∀ v, W (update x i v) = W x) :
    (joint p).E (fun x => W x * log (factor p f A B x)) ≤
    (joint p).E (fun x => W x * log (gain p f P A B x)) := by
  let m := fun x => if skip P A B x then W x else 0
  have hm : ∀ x i, fresh A B i x → ∀ v, m (update x i v) = m x := by
    intro x i hi v
    simp only [m,skip_update h hp hi,skip_fresh h hi]
    split
    · rename_i hn
      rw [shared x i hn hi.1]
    rfl
  have b := step_fair p hf h m hm
  rw [← sub_nonpos, ← Law.sub, ← b]
  apply Law.mono
  intro x
  simp only [gain,m]
  split
  · rw [log_one,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (factor_pos p hf _ _ _)) (hw x)
  simp

end Toth34.Readers

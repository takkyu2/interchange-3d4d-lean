module

public import Toth34.StepPrice
import Mathlib.Tactic.Linarith

/-! A common invariant tilt controls the product of the terminal payoffs.
All expectations are for the full product law, including Bernoulli pins. -/

@[expose] public section
noncomputable section
open Classical Finset Function Real
namespace Toth34.Readers

variable {G V : Type*} [DecidableEq G] [Fintype G] [Fintype V]
  (p : G → Law V) {A B P : Record G V} {f W H : (G → V) → ℝ}


structure Program (G V : Type*) [DecidableEq G] where
  seen : ℕ → Record G V
  init : seen 0 = fun _ => ∅
  step : ∀ k, Step (seen k) (seen (k+1))

omit [Fintype G] [Fintype V] in
theorem Program.incl (r : Program G V) (x : G → V) {k n : ℕ} (h : k ≤ n) :
    r.seen k x ⊆ r.seen n x :=
  monotone_nat_of_le_succ (f := fun j => r.seen j x) (fun j => (r.step j).mono x) h

def score (W Y : (G → V) → ℝ) := (joint p).E (fun x => W x * log (Y x))

theorem score_mul (W : (G → V) → ℝ) {X Y : (G → V) → ℝ}
    (hx : ∀ x, 0 < X x) (hy : ∀ x, 0 < Y x) :
    score p W (fun x => X x * Y x) = score p W X + score p W Y := by
  simp only [score, log_mul (hx _).ne' (hy _).ne', mul_add, Law.add]

def Bound (W : (G → V) → ℝ) (A : Record G V) (Y : (G → V) → ℝ) (c : ℝ) : Prop :=
  ∃ H : (G → V) → ℝ, (∀ x, 0 < H x) ∧ Recorded A H ∧
    (joint p).E H = c ∧ score p W Y ≤ score p W H

variable {Y : (G → V) → ℝ} {c : ℝ}

theorem add_step (hf : ∀ x, 0 < f x) (hw : ∀ x, 0 ≤ W x) (hy : ∀ x, 0 < Y x)
    (h : Step A B) (hp : Stable P)
    (shared : ∀ x i, i ∈ P x → i ∈ B x → ∀ v, W (update x i v) = W x)
    (h0 : Bound p W (combine P A) (fun x => Y x * price p f A x) c) :
    Bound p W (combine P B) (fun x => Y x * price p f B x) c := by
  obtain ⟨H,hh,hr,he,hl⟩ := h0
  refine ⟨fun x => H x * gain p f P A B x, fun x => mul_pos (hh x) (gain_pos p hf _ _ _ x),
    ?_, (gain_mean p hf h hp hr).trans he, ?_⟩
  · intro x i hi v
    dsimp only
    rw [gain_recorded p (f := f) h hp x i hi,hr x i (fun hk => hi ((union_subset_union
      (Subset.refl (P x)) (h.mono x)) hk))]
  have eq : (fun x => Y x * price p f B x) =
      fun x => (Y x * price p f A x) * factor p f A B x := by
    funext x
    rw [factor,mul_assoc,mul_div_cancel₀ _ (price_pos p hf _ _).ne']
  rw [eq, score_mul p W (fun x => mul_pos (hy x) (price_pos p hf _ x))
    (factor_pos p hf _ _), score_mul p W hh (gain_pos p hf _ _ _)]
  exact add_le_add hl (gain_log p hf h hp hw shared)

theorem add_program (r : Program G V) (n : ℕ) (hf : ∀ x, 0 < f x)
    (hr : Recorded (r.seen n) f) (hw : ∀ x, 0 ≤ W x) (hy : ∀ x, 0 < Y x)
    (hp : Stable P)
    (shared : ∀ x i, i ∈ P x → i ∈ r.seen n x → ∀ v, W (update x i v) = W x)
    (h0 : Bound p W P Y c) :
    Bound p W (combine P (r.seen n)) (fun x => Y x * f x) (c * (joint p).E f) := by
  have a (k : ℕ) (hk : k ≤ n) :
      Bound p W (combine P (r.seen k)) (fun x => Y x * price p f (r.seen k) x)
        (c * (joint p).E f) := by
    induction k with
    | zero =>
      obtain ⟨H,hh,ht,he,hl⟩ := h0
      simp only [r.init,price_empty]
      have hconst : ∀ _x : G → V, 0 < (joint p).E f := fun _ => (joint p).pos hf
      refine ⟨fun x => H x * (joint p).E f, fun x => mul_pos (hh x) (hconst x),?_,?_,?_⟩
      · intro x i hi v
        dsimp only
        rw [ht x i (by simpa [combine] using hi)]
      · rw [Law.mul_const,he]
      rw [score_mul p W hy hconst,score_mul p W hh hconst]
      exact add_le_add_left hl _
    | succ k ih =>
      exact add_step p hf hw hy (r.step k) hp
        (fun x i hi h => shared x i hi (r.incl x hk h)) (ih (by omega))
  simpa only [price_full p (r.step n).left hr] using a n le_rfl

theorem bound_self (hw : ∀ x, 0 < W x) (h : Bound p W A W c) :
    (joint p).E W ≤ c := by
  obtain ⟨H,hh,_,he,hl⟩ := h
  have h₁ : (joint p).E (fun x => W x * log (H x) - W x * log (W x)) ≤
      (joint p).E (fun x => H x - W x) := by
    apply Law.mono
    intro x
    rw [← mul_sub, ← log_div (hh x).ne' (hw x).ne']
    apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hh x) (hw x)))
      (hw x).le).trans
    rw [mul_sub,mul_div_cancel₀ _ (hw x).ne',mul_one]
  rw [Law.sub,Law.sub,he] at h₁
  exact sub_nonneg.mp ((sub_nonneg.mpr hl).trans h₁)

variable {I : Type*}

def collected (r : I → Program G V) (n : ℕ) (s : Finset I) : Record G V :=
  fun x => s.biUnion fun i => (r i).seen n x

omit [Fintype G] [Fintype V] in
theorem collected_stable (r : I → Program G V) (n : ℕ) (s : Finset I) :
    Stable (collected r n s) := by
  intro x j hj v
  refine Finset.biUnion_congr rfl ?_
  intro i hi
  exact ((r i).step n).left x j (fun h => hj (mem_biUnion.mpr ⟨i,hi,h⟩)) v

def InvariantOnPairs (r : I → Program G V) (n : ℕ) (T : Finset I)
    (W : (G → V) → ℝ) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ x k, k ∈ (r i).seen n x → k ∈ (r j).seen n x →
    ∀ v, W (update x k v) = W x

theorem product_bound (r : I → Program G V) (n : ℕ) (T : Finset I)
    (X : I → (G → V) → ℝ) (hp : ∀ i ∈ T, ∀ x, 0 < X i x)
    (hr : ∀ i ∈ T, Recorded ((r i).seen n) (X i))
    (hi : InvariantOnPairs r n T (fun x => ∏ i ∈ T, X i x)) :
    (joint p).E (fun x => ∏ i ∈ T, X i x) ≤ ∏ i ∈ T, (joint p).E (X i) := by
  let w := fun x => ∏ i ∈ T, X i x
  have hu (s : Finset I) (ht : s ⊆ T) (x : G → V) : 0 < ∏ i ∈ s, X i x :=
    prod_pos fun i h => hp _ (ht h) x
  have hw : ∀ x, 0 ≤ w x := fun x => (hu T (Subset.refl _) x).le
  have aux (s : Finset I) (ht : s ⊆ T) :
      Bound p w (collected r n s) (fun x => ∏ i ∈ s, X i x) (∏ i ∈ s, (joint p).E (X i)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [prod_empty]
      exact ⟨fun _ => 1,fun _ => one_pos,fun _ _ _ _ => rfl, Law.const _ _, le_rfl⟩
    | @insert i s h ih =>
      have sub : s ⊆ T := (subset_insert _ _).trans ht
      have hit := ht (mem_insert_self i s)
      have pair : ∀ x k, k ∈ collected r n s x → k ∈ (r i).seen n x →
          ∀ v, w (update x k v) = w x := by
        intro x k hk hki
        obtain ⟨j,hj,hkj⟩ := mem_biUnion.mp hk
        exact hi j (sub hj) i hit (by rintro rfl; contradiction) x k hkj hki
      have eq : collected r n (insert i s) = combine (collected r n s) ((r i).seen n) := by
        funext x
        simp [collected,combine,biUnion_insert,union_comm]
      rw [eq,prod_insert h,mul_comm]
      simp only [prod_insert h,mul_comm (X i _)]
      exact add_program p (r i) n (hp i hit) (hr i hit) hw (hu s sub)
        (collected_stable _ _ _) pair (ih sub)
  exact bound_self p (hu T (Subset.refl _)) (aux _ (Subset.refl _))

end Toth34.Readers

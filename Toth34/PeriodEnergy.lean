module

public import Toth34.Output

/-! A one-period upper bound without assumptions on transience or on the number of circuits. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers Route

namespace Circuit

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Circuit I X) (p : I → Law Bool) (P : Finset (I × X)) (ω : I → Bool)
  (i : I) (T : Finset X)

def success := C.before p P (face i T) ω i
def returnSum := ∑ x ∈ T, C.after p P (face i T) ω i x

theorem through (h : 0 < (joint p).mass ω) (j : I) (n : ℕ)
    (hr : C.next^[n] j = i) (ha : i ∉ trace C.next j n) (x : X) :
    C.before p P (face i T) ω j x ≤
      (C.heat p P ω).run (trace C.next j n).reverse (C.success p P ω i T) x := by
  induction n generalizing j x with
  | zero =>
    change j = i at hr
    subst j
    exact le_rfl
  | succ n ih =>
    rw [trace_cons] at ha ⊢
    have hs := not_or.mp (mt List.mem_cons.mpr ha)
    have hl := C.lower p P (face i T) ω h (i := j) (x := x)
      (by simp [Ne.symm hs.1])
    rw [C.harmonic] at hl
    rw [List.reverse_cons,Heat.snoc]
    exact hl.trans ((C.heat p P ω).step_mono j
      (ih (C.next j) hr hs.2) x)

theorem period_upper (h : 0 < (joint p).mass ω) (x : X) :
    C.after p P (face i T) ω i x ≤
      (C.heat p P ω).run (C.tour i).reverse (C.success p P ω i T) x := by
  have r := C.back i
  have d := C.once i
  unfold tour
  cases e : Fintype.card I with
  | zero => exact ((Fintype.card_pos_iff.mpr ⟨i⟩).ne' e).elim
  | succ n =>
    rw [e,trace_cons,List.nodup_cons] at d
    rw [e] at r
    rw [trace_cons,List.reverse_cons,Heat.snoc,C.harmonic]
    exact (C.heat p P ω).step_mono _ (C.through p P ω i T h (C.next i) n r d.1) _

theorem boundary (h : 0 < (joint p).mass ω) (ht : face i T ⊆ P)
    {x : X} (hx : x ∈ T) : C.success p P ω i T x = 1 := by
  have he : (i,x) ∈ face i T := by simp [hx]
  rw [success,C.pin_value _ _ _ _ h (ht he),ind_true he]

theorem failure (h : 0 < (joint p).mass ω) {F : Finset X} (hf : face i F ⊆ P)
    (hd : Disjoint F T) {x : X} (hx : x ∈ F) : C.success p P ω i T x = 0 := by
  rw [success,C.pin_value _ _ _ _ h (hf (by simp [hx]))]
  simp [disjoint_left.mp hd hx]

theorem return_upper (h : 0 < (joint p).mass ω) :
    C.returnSum p P ω i T ≤ T.card := by
  have t := sum_le_card_nsmul T _ 1
    (fun x _ => (C.after_unit p P (face i T) ω h i x).2)
  simpa [returnSum] using t

theorem both_ends (h : 0 < (joint p).mass ω) (ht : face i T ⊆ P)
    {l m r : List I} (eq : C.tour i = l ++ m ++ r) :
    2 * (C.returnSum p P ω i T + (sq (C.success p P ω i T) - T.card)) ≤
      sq ((C.heat p P ω).run l (C.success p P ω i T)) +
      sq ((C.heat p P ω).run r.reverse (C.success p P ω i T)) := by
  let f := C.success p P ω i T
  let g := C.after p P (face i T) ω i
  have le : C.returnSum p P ω i T + (sq f - T.card) ≤ dot f g := by
    have diff : C.returnSum p P ω i T - T.card ≤ dot f g - sq f := by
      rw [returnSum,dot,sq,dot,← sum_sub_distrib,← mul_one (T.card:ℝ),← nsmul_eq_mul,
        ← sum_const,← sum_sub_distrib]
      refine le_trans (b := ∑ x ∈ T, (f x * g x - f x * f x)) (le_of_eq ?_) ?_
      · exact sum_congr rfl fun x hx => by
          rw [show f x = 1 from C.boundary p P ω i T h ht hx,one_mul,one_mul]
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro x _ hx
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (C.lower p P (face i T) ω h (i := i) (x := x) (by simp [hx]))
        (C.before_unit _ _ _ _ h _ x).1)
    linarith only [diff]
  have b := le.trans (dot_mono (fun x => (C.before_unit p P (face i T) ω h i x).1)
    (C.period_upper p P ω i T h))
  rw [eq] at b
  exact (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2)).trans (Heat.ends _ _ _ _ _)

theorem mean_eq (M : Law (Finset (I × X))) (E : Finset (I × X)) :
    C.wiring.testMean p E (face i T) M =
      M.E (fun R => (joint p).E (fun w => C.returnSum p (E ∪ face i T ∪ R) w i T)) / T.card := by
  rw [Wiring.testMean,card_face,face,sum_image
    (show Set.InjOn (fun x : X => (i,x)) (T : Set X) from fun _ _ _ _ h => congrArg Prod.snd h)]
  congr 1
  simp only [returnSum,after,Law.sum]
  simp_rw [Law.total]
  simp only [Wiring.hits,Law.prob]
  rfl

end Circuit
end Toth34

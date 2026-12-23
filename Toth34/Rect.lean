module

public import Toth34.Cube

/-! Coordinate paths lying in two prescribed faces of a rectangle. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

variable {d : ℕ} {u v w z : Coord d} {r M : ℕ}

def Box (u v w : Coord d) := ∀ i,
  min (u i) (v i) ≤ w i ∧ w i ≤ max (u i) (v i)

namespace Box

theorem left : Box u v u := fun _ => ⟨min_le_left _ _,le_max_left _ _⟩
theorem right : Box u v v := fun _ => ⟨min_le_right _ _,le_max_right _ _⟩
theorem symm (h : Box u v w) : Box v u w := by
  intro i; rw [min_comm,max_comm]; exact h i

theorem inside (h : Box u v w) (a : Close r z u) (b : Close r z v) : Close r z w := by
  intro i
  have hc := h i
  have ha := a i
  have hb := b i
  rw [abs_le] at ha hb ⊢
  omega

theorem sub {y : Coord d} (h : Box w z y) (a : Box u v w) (b : Box u v z) : Box u v y := by
  intro i
  have hc := h i
  have ha := a i
  have hb := b i
  omega

theorem eq (h : Box u v w) {i : Fin d} (e : u i = v i) : w i = u i := by
  have := h i; omega

theorem corner (u v : Coord d) (i : Fin d) : Box u v (update u i (v i)) := by
  intro k
  by_cases e : k = i
  · subst k; rw [update_self]; exact Box.right (u := u) (v := v) i
  rw [update_of_ne e]
  exact Box.left (u := u) (v := v) k

end Box

@[simp] theorem bump_zero (u : Coord d) (i : Fin d) : bump u i 0 = u := by
  simp [bump]

theorem bump_bump (u : Coord d) (i : Fin d) (s t : ℤ) :
    bump (bump u i s) i t = bump u i (s+t) := by
  ext k
  by_cases e : k = i
  · subst k; simp [add_assoc]
  simp [bump_ne _ e]

theorem bump_add (u z : Coord d) (i : Fin d) (t : ℤ) :
    bump u i t + z = bump (u+z) i t := by
  ext k
  by_cases e : k = i
  · subst k; simp [add_right_comm]
  simp [bump_ne _ e]

def Gradient (P : Coord d → Prop) (f : Coord d → ℝ) (D : ℝ) :=
  ∀ x i, P x → P (bump x i 1) → |f x - f (bump x i 1)| ≤ D

namespace Gradient
variable {P : Coord d → Prop} {f : Coord d → ℝ} {D : ℝ}

theorem along (g : Gradient P f D) (i : Fin d) (n : ℕ)
    (a : ∀ k : ℕ, k ≤ n → P (bump u i k)) : |f u - f (bump u i n)| ≤ n * D := by
  induction n with
  | zero => simp
  | succ n ih =>
    have s := g _ i (a n (by omega))
    rw [bump_bump] at s
    rw [Nat.cast_add,Nat.cast_one]
    refine (abs_sub_le _ (f (bump u i n)) _).trans ?_
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add (ih (fun k hk => a _ (by omega))) (s (by simpa using a (n+1) le_rfl))

theorem up (g : Gradient P f D) (hd : 0 ≤ D) (i : Fin d) (h : Close M u v)
    (hu : u i ≤ v i) (he : ∀ k, k ≠ i → u k = v k)
    (a : ∀ w, Box u v w → P w) : |f u - f v| ≤ M*D := by
  let n := (v i - u i).toNat
  have hn : (n:ℤ) = v i - u i := Int.toNat_of_nonneg (by omega)
  have hm : n ≤ M := by have := abs_le.mp (h i); omega
  have e : bump u i n = v := by
    ext k
    by_cases ek : k = i
    · subst k; rw [bump_same]; omega
    rw [bump_ne _ ek,he _ ek]
  have b (m : ℕ) (hm : m ≤ n) : P (bump u i m) := by
    apply a
    intro k
    by_cases ek : k = i
    · subst k; rw [bump_same]; omega
    rw [bump_ne _ ek]; exact Box.left (u := u) (v := v) k
  have t := g.along i n b
  rw [e] at t
  exact t.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hd)

theorem line (g : Gradient P f D) (hd : 0 ≤ D) (i : Fin d) (h : Close M u v)
    (he : ∀ k, k ≠ i → u k = v k) (a : ∀ w, Box u v w → P w) : |f u - f v| ≤ M*D := by
  rcases le_total (u i) (v i) with e|e
  · exact g.up hd i h e he a
  rw [abs_sub_comm]
  exact g.up hd i h.symm e (fun k hk => (he k hk).symm) (fun w hw => a w hw.symm)

theorem axes (g : Gradient P f D) (hd : 0 ≤ D) (s : Finset (Fin d)) (h : Close M u v)
    (he : ∀ k, k ∉ s → u k = v k) (a : ∀ w, Box u v w → P w) :
    |f u - f v| ≤ s.card * (M*D) := by
  induction s using Finset.induction_on generalizing u with
  | empty =>
    have e : u = v := funext fun k => he _ (notMem_empty _)
    simp [e]
  | @insert i s hi ih =>
    let y := update u i (v i)
    have ey : Box u v y := Box.corner _ _ _
    have t := g.line hd i (ey.inside (Close.refl M u) h)
      (fun k hk => (update_of_ne hk _ _).symm) (fun w hw => a w (hw.sub Box.left ey))
    have r := ih (u := y) (ey.inside h.symm (Close.refl M v) |>.symm)
    have p (k) (hk : k ∉ s) : y k = v k := by
      by_cases e : k = i
      · subst k; exact update_self _ _ _
      exact (update_of_ne e _ _).trans (he k (by simp [e,hk]))
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (abs_sub_le _ (f y) _).trans
      (add_le_add t (r p (fun w hw => a w (hw.sub ey Box.right))))

theorem rect (g : Gradient P f D) (hd : 0 ≤ D) (h : Close M u v)
    (a : ∀ w, Box u v w → P w) : |f u - f v| ≤ d * (M*D) := by
  simpa using g.axes hd univ h (by simp) a

theorem faces (g : Gradient P f D) (hd : 0 ≤ D) (h : Close M u v)
    {i k : Fin d} (hne : k ≠ i)
    (a : ∀ w, Box u v w → w i = u i ∨ w k = v k → P w) :
    |f u - f v| ≤ d * (M*D) := by
  let y := update v i (u i)
  have hy : Box u v y := (Box.corner v u i).symm
  have e : u i = y i := by simp [y]
  have ek : v k = y k := (update_of_ne hne _ _).symm
  have t := g.axes hd (univ.erase i) (hy.inside (Close.refl M u) h)
    (by simpa using e) (fun w hw => a w (hw.sub Box.left hy) (.inl (hw.eq e)))
  have b := g.line hd i (hy.inside h.symm (Close.refl M v)).symm
    (fun l hl => update_of_ne hl _ _) (fun w hw => a w (hw.sub hy Box.right) (.inr (hw.symm.eq ek)))
  refine (abs_sub_le _ (f y) _).trans ((add_le_add t b).trans_eq ?_)
  rw [← add_one_mul,← Nat.cast_add_one,card_erase_add_one (mem_univ i),card_univ,Fintype.card_fin]

end Gradient
end Toth34.Grid

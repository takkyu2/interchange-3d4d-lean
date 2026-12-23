module

public import Toth34.LevelsGrid
public import Toth34.Risk

/-! From a regular point to the same terminal value, using the whole regular window. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

variable {d N : ℕ} {X : Type} [DecidableEq X] [Fintype X] {G : Ground X} {B J j R : ℕ}

def anchor (B j : ℕ) (y : Coord d) := down (B^j) y

theorem anchor_up (hb : 0 < B) (j : ℕ) (y : Coord d) :
    Close (2*B) (anchor B j y) (dil B (anchor B (j+1) y)) := by
  have hp := pow_pos hb j
  apply compress hp
  rw [dil_dil,← pow_succ]
  refine (round hp y).symm.extend (round (pow_pos hb _) y) ?_
  rw [show B^j * (2*B) = 2 * B^(j+1) by ring]
  have := Nat.pow_le_pow_right hb (show j ≤ j + 1 by omega)
  omega

theorem window_inside {x y w : Coord d} (hb : 0 < B) (a : Close R x y)
    (g : Close (3000*B) (anchor B j y) w) :
    Close (R + 10000*B*B^j) x (loc B j w) := by
  have b := round (pow_pos hb j) y
  refine (a.tri b).extend (g.dilate (B^j)) ?_
  rw [mul_comm (B^j) (3000*B),mul_assoc 3000,mul_assoc 10000]
  have := Nat.le_mul_of_pos_left (B^j) hb
  omega

def patch (G : Ground X) (B R : ℕ) (O : Finset X) (f : X → ℝ) (x : X) (j : ℕ) :=
  charge G O f x (R + 30000*B*B^j)

def pathFactor (B : ℕ) : ℝ := 4 * (3000*B:ℕ) * 256

def fluct (G : Ground X) (B R : ℕ) (O : Finset X) (f : X → ℝ) (x : X) (j : ℕ) :=
  pathFactor B * ((1/16:ℝ)^j * Real.sqrt (patch G B R O f x j))

def osc (G : Ground X) (B J R : ℕ) (O : Finset X) (f : X → ℝ) (x : X) :=
  ∑ j ∈ range (J+1), fluct G B R O f x j

omit [Fintype X] in
theorem osc_nonneg (G : Ground X) (B J R : ℕ) (O : Finset X) (f : X → ℝ) (x : X) :
    0 ≤ osc G B J R O f x := by
  apply sum_nonneg
  intro i _
  unfold fluct pathFactor
  positivity

namespace Chart
variable (C : Chart d N G) {x : X} {y v : Coord d} {O : Finset X} (f : X → ℝ)

omit [DecidableEq X] in
theorem anchor_top (h : RangeOK B N J) (hr : R ≤ N) (ay : Close R (C.root x) y) :
    Close (3000*B) (anchor B J y) 0 := by
  have bp : 0 < B := by linarith [h.base]
  apply compress (pow_pos bp J)
  rw [dil_zero]
  refine (round (pow_pos bp _) y).symm.extend (ay.symm.tri (C.height x).symm) ?_
  rw [mul_comm (B^J),mul_assoc 3000]
  have g := h.high
  rw [mul_assoc 1000] at g
  have := Nat.le_mul_of_pos_left (B^J) bp
  omega

theorem compare_anchor (h : RangeOK B N J) (bl : Ample B) (hd : 3 ≤ d) (hu : d ≤ 4)
    (hj : j ≤ J) (hx : ¬ C.irregular B J R O x) (ay : Close R (C.root x) y)
    (hv : Close (3000*B) (anchor B j y) v) :
    |C.value B O f j (anchor B j y) - C.value B O f j v| ≤ fluct G B R O f x j := by
  have bp : 0 < B := by linarith [h.base]
  have kp := coeff_pos j
  have g : Gradient (Close (3000*B) (anchor B j y)) (C.value B O f j)
      (coeff j * Real.sqrt (patch G B R O f x j)) := by
    intro w i hw he
    have e := window_inside bp ay hw
    refine (C.decay O f h bl hd hu hj _ _
      (C.regular_at hx bp hj e) (C.regular_at hx bp hj (window_inside bp ay he))
      (close_bump _ _ (by decide))).trans ?_
    apply mul_le_mul_of_nonneg_left _ kp.le
    apply Real.sqrt_le_sqrt
    have a := C.project e
    rw [C.repr] at a
    refine C.charge_le O f a ?_
    rw [mul_assoc 10000,mul_assoc 30000]
    have := Nat.le_mul_of_pos_left (B^j) bp
    omega
  refine (g.rect (by positivity) hv (fun w hw => hw.inside (Close.refl _ _) hv)).trans ?_
  refine (mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ 4 by exact_mod_cast hu)
    (by positivity)).trans_eq ?_
  unfold coeff fluct pathFactor
  ring

theorem transfer (h : RangeOK B N J) (bl : Ample B) (hd : 3 ≤ d) (hu : d ≤ 4)
    (hj : j ≤ J) (hx : ¬ C.irregular B J R O x) (ay : Close R (C.root x) y) :
    |C.value B O f j (anchor B j y) - C.value B O f (j+1) (anchor B (j+1) y)| ≤
      fluct G B R O f x j := by
  rw [value,slide]
  apply avg_bound (nonempty_cube _ _)
  intro z hz
  exact C.compare_anchor f h bl hd hu hj hx ay
    ((anchor_up (by linarith [h.base]) _ _).extend (C.offset B O j _ hz) (by omega))

theorem terminal (h : RangeOK B N J) (bl : Ample B) (hd : 3 ≤ d) (hu : d ≤ 4) (hr : R ≤ N)
    (hx : ¬ C.irregular B J R O x) (z : X) (hz : z ∉ O) (he : G.dist x z ≤ R) :
    |f z - C.value B O f J 0| ≤ osc G B J R O f x := by
  obtain ⟨y,hy,ay⟩ := C.near he
  have h0 : C.proj y ∉ O := hy.symm ▸ hz
  have a (j : ℕ) (hj : j ≤ J) :
      |f z - C.value B O f j (anchor B j y)| ≤ ∑ i ∈ range j, fluct G B R O f x i := by
    induction j with
    | zero => simp [anchor,value,C.pick_free _ h0,hy]
    | succ j ih =>
      rw [sum_range_succ]
      exact (abs_sub_le _ (C.value B O f j (anchor B j y)) _).trans
        (add_le_add (ih (by omega)) (C.transfer f h bl hd hu (by omega) hx ay))
  rw [osc,sum_range_succ]
  exact (abs_sub_le _ (C.value B O f J (anchor B J y)) _).trans
    (add_le_add (a J le_rfl) (C.compare_anchor f h bl hd hu le_rfl hx ay (C.anchor_top h hr ay)))

end Chart
end Toth34.Grid

module

public import Toth34.Averaging

/-! Multiscale means on the universal cover. No periodic alignment of the averaging cubes. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

variable {d N : ℕ} {X : Type} [DecidableEq X] [Fintype X] {G : Ground X} {B J j : ℕ}

def slide (B : ℕ) (g : Coord d → ℝ) (w : Coord d) :=
  avg (cube (0 : Coord d) B) (fun z => g (w+z))

namespace Chart
variable (C : Chart d N G) (B : ℕ) (O : Finset X) (f : X → ℝ)

def value : ℕ → Coord d → ℝ
  | 0, u => f (C.proj (C.pick O u))
  | j+1, u => slide B (value j) (C.shift B O j u)

theorem value_unit (hf : UnitVal f) (j : ℕ) : UnitVal (C.value B O f j) := by
  induction j with
  | zero => intro u; rw [value]; exact hf _
  | succ j ih =>
    intro u
    rw [value,slide]
    exact avg_unit (fun _ => ih _)

variable {B} {u v : Coord d}

def Decay (B j : ℕ) :=
  ∀ u v, C.Clear B O j u → C.Clear B O j v → Close 1 u v →
    |C.value B O f j u - C.value B O f j v| ≤
      coeff j * Real.sqrt (C.atBlock B O f j u)

theorem translate_gradient (h : RangeOK B N J) (hj : j+1 ≤ J) (bl : Ample B)
    (hd : 3 ≤ d) (hu : d ≤ 4) (ih : C.Decay O f B j) (u : Coord d) :
    Gradient (fun w => ∀ z ∈ cube (0 : Coord d) B, w+z ∈ region B u ∧ C.Clear B O j (w+z))
      (slide B (C.value B O f j)) (coeff j * Real.sqrt (C.atBlock B O f (j+1) u) / (320*B)) := by
  intro w i hw hy
  have bp : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by linarith [h.base])
  apply avg_step (nonempty_cube _ _) (p := fun z => C.atBlock B O f j (w+z))
    (coeff_pos j).le (by positivity) (C.block_nonneg O f _ _) (fun _ => C.block_nonneg _ _ _ _)
    _ (C.block_sum O f h hj hu (fun z hz => (hw z hz).1)) (plenty bl hd)
  intro z hz
  exact ih _ _ (hw z hz).2 (hy z hz).2 ((close_bump w i (r := 1) (z := 1) (by decide)).translate z)

theorem decay_next (h : RangeOK B N J) (hj : j+1 ≤ J) (bl : Ample B)
    (hd : 3 ≤ d) (hu : d ≤ 4) (ih : C.Decay O f B j) : C.Decay O f B (j+1) := by
  intro u v ha hb hv
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨k,hk⟩ := other_axis hd i
  have g := C.translate_gradient O f h hj bl hd hu ih u
  rw [value,value]
  have hp := (coeff_pos j).le
  refine le_trans (g.faces (by positivity) (C.shift_close B O j hv) hk ?_)
    (gain hu (by linarith [h.base]) _ _)
  intro w hw we z hz
  exact ⟨C.translate_mem hv hw hz,translate_clear hv ha hb h.base hw we hz⟩

theorem decay (h : RangeOK B N J) (bl : Ample B) (hd : 3 ≤ d) (hu : d ≤ 4) (hj : j ≤ J) :
    C.Decay O f B j := by
  induction j with
  | zero =>
    intro u v ha hb hv
    have hn := h.atScale (Nat.zero_le _)
    rw [pow_zero,mul_one] at hn
    simpa only [value,coeff,pow_zero,mul_one] using base_diff ha (by omega) hd hu hb hv f
  | succ j ih => exact C.decay_next O f h hj bl hd hu (ih (by omega))

end Chart
end Toth34.Grid

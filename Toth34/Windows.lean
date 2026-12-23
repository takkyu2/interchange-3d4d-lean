module

public import Toth34.Score

/-! Two disjoint windows of complete sweeps within the single period. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers
variable {X I : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X] [Nonempty X]
  {G : Ground X} {s : Horizon} {D : Spatial G s} {p : I → Law Bool}
  {C : Circuit I X} {a : Levels}


def Windows (C : Circuit I X) (G : Ground X) (n : ℕ) :=
  ∀ i, ∃ (L R : List (List I)) (m : List I), L.length = n ∧ R.length = n ∧
    (∀ l ∈ L, G.Sweep C.edge l) ∧ (∀ l ∈ R, G.Sweep C.edge l) ∧
    C.tour i = L.flatten ++ m ++ R.flatten.reverse

namespace Experiment

variable (e : Experiment C p D a) (r : Pace G s p)

def response (o : Outcome I X) := C.returnSum p (e.pin o) o.2 e.i e.T

theorem starting : e.score [] 0 ≤
    e.μ.E (fun o => ind (e.ok o) * (sq (e.f o) - e.T.card)) + 2*e.T.card/e.K*e.T.card := by
  rw [score,← e.μ.const (2*e.T.card/e.K*e.T.card),← Law.add]
  apply Law.mono_on
  intro o ho
  have hw := e.clock_pos ho
  by_cases ha : e.ok o
  case neg =>
    rw [ind_false ha,zero_mul,zero_mul,zero_add]
    have := e.kpos
    positivity
  rw [ind_true ha,one_mul,one_mul,Y,Heat.nil]
  have h := (e.placed ha).initial (f := e.f o)
    (fun _ => C.boundary _ _ _ _ _ hw (e.pin_T o))
    (fun _ => C.failure _ _ _ _ _ hw (e.pin_F o) ha.2.2.1)
  -- The full norm, including the interior term, is retained here.
  exact h


theorem on_event (win : Windows C G r.n) :
    e.μ.E (fun o => ind (e.ok o) * e.response o) ≤
      2*e.T.card/e.K*e.T.card + PaceError r * e.T.card := by
  obtain ⟨L,R,m,ln,rn,ls,rs,eq⟩ := win e.i
  have h := C.full e.i
  rw [eq] at h
  obtain ⟨k,h₁,hR⟩ := h.split
  obtain ⟨j,hL,_⟩ := h₁.split
  have hR' := hR.reverse
  rw [List.reverse_reverse] at hR'
  have nd : (C.tour e.i).Nodup := C.once _
  rw [eq,List.nodup_append,List.nodup_append,List.nodup_reverse] at nd
  have b := e.end_score r L hL ls nd.1.1 ln
  have c := e.end_score r R hR' rs nd.2.1 rn
  have d : 2 * (e.μ.E (fun o => ind (e.ok o) * e.response o) +
      e.μ.E (fun o => ind (e.ok o) * (sq (e.f o) - e.T.card))) ≤
      e.score L.flatten 1 + e.score R.flatten 1 := by
    rw [← Law.add,← Law.const_mul,score,score,← Law.add]
    apply Law.mono_on
    intro o ho
    rw [← mul_add,← mul_add,mul_left_comm 2]
    apply mul_le_mul_of_nonneg_left _ (ind_mem _).1
    have y := C.both_ends p (e.pin o) o.2 e.i e.T (e.clock_pos ho) (e.pin_T o) eq
    rw [List.reverse_reverse] at y
    rw [Y,Y,data_one]
    exact y
  linarith only [e.starting,b,c,d]

theorem full_mean (win : Windows C G r.n) :
    e.μ.E e.response ≤
      (2*e.T.card/e.K + PaceError r + (a.δ/8 + (4/e.K + a.δ/16))) * e.T.card := by
  rw [add_mul,add_mul]
  refine le_trans ?_ (add_le_add (e.on_event r win)
    (mul_le_mul_of_nonneg_right e.not_ok e.tpos.le))
  rw [Law.prob,← Law.mul_const,← Law.add]
  apply e.μ.mono_on
  intro o ho
  by_cases h : e.ok o
  · simp [h]
  simp only [ind_false h,ind_true h,zero_mul,one_mul,zero_add]
  exact C.return_upper p (e.pin o) o.2 e.i e.T (e.clock_pos ho)

theorem numeric (error : 2*(G.edges.card*r.q) ≤ a.δ/16) :
    2*e.T.card/e.K + PaceError r + (a.δ/8 + (4/e.K + a.δ/16)) ≤ e.ρ/2 := by
  have h : 2*e.T.card/e.K = e.ρ/512 := by
    have := e.tpos
    have := e.rpos
    unfold K Levels.count
    field_simp
    ring
  have g : 4/e.K ≤ e.ρ/256 := by
    have hh : 1 ≤ (e.T.card:ℝ) := by exact_mod_cast card_pos.mpr e.ne
    linarith only [h,div_le_div_of_nonneg_right
      (show (2:ℝ) ≤ 2*e.T.card by linarith) e.kpos.le,
      show 4/e.K = 2 * (2/e.K) by ring]
  unfold PaceError
  linarith [e.lo,e.rpos,e.fits.error]

theorem result (win : Windows C G r.n) (error : 2*(G.edges.card*r.q) ≤ a.δ/16) :
    C.wiring.testMean p e.E (face e.i e.T) e.pins ≤ e.ρ/2 := by
  rw [mean,div_le_iff₀ e.tpos]
  exact (e.full_mean r win).trans
    (mul_le_mul_of_nonneg_right (e.numeric r error) e.tpos.le)

end Experiment

theorem Pace.onePoint (r : Pace G s p) (fit : D.Fits a) (win : Windows C G r.n)
    (error : 2*(G.edges.card*r.q) ≤ a.δ/16) : (C.deck p).OnePoint a D.tests := by
  intro E i T ρ A sh ne lo hi K M fail sparse
  let e : Experiment C p D a := ⟨E,i,T,ρ,A,sh,ne,lo,hi,fit,fail,sparse⟩
  exact e.result r win error

theorem Pace.pair (r : Pace G s p) (fit : D.Fits a) (win : Windows C G r.n)
    (error : 2*(G.edges.card*r.q) ≤ a.δ/16) :
    (1/2) / a.N₀ ≤ (joint p).E (C.deck p).paired :=
  (C.deck p).pair_bound a D.tests fit.cap fit.few (r.onePoint fit win error) fit.initial

end Toth34

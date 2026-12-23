module

public import Toth34.AvgCharge

/-! Averaging the interpolation on one fixed good event, common to both ends. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Readers
variable {X I : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X] [Nonempty X]
  {G : Ground X} {s : Horizon} {D : Spatial G s} {p : I → Law Bool}
  {C : Circuit I X} {a : Levels}

namespace Experiment

variable (e : Experiment C p D a)

def f (o : Outcome I X) := C.success p (e.pin o) o.2 e.i e.T
def Y (l : List I) (t : ℝ) (o : Outcome I X) :=
  (C.heat p (e.pin o) o.2).run l (data e.T o.1.2 (e.f o) t)
def score (l : List I) (t : ℝ) :=
  e.μ.E fun o => ind (e.ok o) * sq (e.Y l t o)

def PaceError (r : Pace G s p) := s.error + 2*(G.edges.card*r.q)

variable (r : Pace G s p)

theorem one_sweep {l m : List I} {j k : I} {rev : Bool}
    (prev : C.Segment rev e.i l j) (cur : C.Segment rev j m k)
    (sweep : G.Sweep C.edge m)
    (tail : ∀ x, (joint p).E (fun w => G.escape C.edge r.q l s.R w x) ≤ 1/s.u)
    (t : ℝ) (t0 : 0 ≤ t) (t1 : t + 1/r.n ≤ 1) :
    e.score (l ++ m) (t + 1/r.n) ≤ e.score l t + 1/r.n * (PaceError r * e.T.card) := by
  let d (o : Outcome I X) := D.expense C r.q (e.pin o) o.2 l j e.T o.1.2 e.K
  have g (o : Outcome I X) (ho : 0 < e.μ.mass o) :
      ind (e.ok o) * sq (e.Y (l ++ m) (t + 1/r.n) o) ≤
        ind (e.ok o) * sq (e.Y l t o) +
          1/r.n * (ind (e.ok o) * d o + 2*e.T.card*sweepFire m o.2) := by
    by_cases a : e.ok o
    case neg =>
      rw [ind_false a,zero_mul,zero_mul,zero_mul,zero_add,zero_add]
      have h : 0 ≤ sweepFire m o.2 := (ind_mem _).1
      positivity
    rw [ind_true a,one_mul,one_mul,one_mul]
    have hw := e.clock_pos ho
    exact r.increment C (e.pin o) o.2 (e.placed a) prev cur sweep (e.pin_T o) (e.pin_F o)
      (e.f o) (C.before_unit _ _ _ _ hw _) (fun _ => C.boundary _ _ _ _ _ hw (e.pin_T o))
      (fun _ => C.failure _ _ _ _ _ hw (e.pin_F o) a.2.2.1) t t0 t1
  have h := e.μ.mono_on g
  rw [Law.add,Law.const_mul,Law.add,Law.const_mul,e.μ_clock (sweepFire m)] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact (add_le_add (e.expenses r j tail)
    (mul_le_mul_of_nonneg_left (active_mean r sweep) (by positivity : 0 ≤ (2:ℝ)*e.T.card))).trans_eq
    (by unfold PaceError; ring)

theorem prefix_score (L : List (List I)) {rev : Bool} {j : I}
    (seg : C.Segment rev e.i L.flatten j) (sweep : ∀ l ∈ L, G.Sweep C.edge l)
    (nd : L.flatten.Nodup) (len : L.length ≤ r.n) :
    e.score L.flatten (L.length / (r.n:ℝ)) ≤
      e.score [] 0 + L.length / (r.n:ℝ) * (PaceError r * e.T.card) := by
  induction L using List.reverseRecOn generalizing j with
  | nil => simp
  | append_singleton L m ih =>
    simp only [List.flatten_append,List.flatten_singleton] at seg nd ⊢
    simp only [List.length_append,List.length_singleton] at len ⊢
    obtain ⟨k,prev,cur⟩ := seg.split
    have nd' := (List.nodup_append.mp nd).1
    have sw : ∀ l ∈ L, G.Sweep C.edge l := fun l hl => sweep l (by simp [hl])
    have le : L.length ≤ r.n := by omega
    have bd := ih prev sw nd' le
    have time : L.length * r.q ≤ 2 * s.u :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) r.pos.le).trans r.upper
    have tail := fun x => Ground.escape_mean p r.law r.pos.le r.small L sw nd'
      x s.R s.up s.radius time
    have t : (L.length:ℝ)/r.n + 1/r.n ≤ 1 := by
      rw [← add_div,div_le_iff₀ r.npos,one_mul]
      exact_mod_cast len
    have e' := e.one_sweep r prev cur (sweep m (by simp)) tail _ (by positivity) t
    rw [Nat.cast_add,Nat.cast_one,add_div]
    linarith only [e',bd]

theorem end_score (L : List (List I)) {rev : Bool} {j : I}
    (seg : C.Segment rev e.i L.flatten j) (sweep : ∀ l ∈ L, G.Sweep C.edge l)
    (nd : L.flatten.Nodup) (len : L.length = r.n) :
    e.score L.flatten 1 ≤ e.score [] 0 + PaceError r * e.T.card := by
  have h := e.prefix_score r L seg sweep nd len.le
  rwa [len,div_self r.npos.ne',one_mul] at h

end Experiment
end Toth34

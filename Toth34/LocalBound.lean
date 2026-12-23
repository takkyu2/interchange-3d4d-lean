module

public import Toth34.Growth

/-! A uniform escape estimate valid at each prefix of either end of a period. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

open Real Readers

namespace Ground
variable {I X : Type} [DecidableEq X] (G : Ground X)

def weight (x : X) (R : ℕ) (y : X) := exp (((G.dist x y : ℝ) - R) / 2)

omit [DecidableEq X] in
theorem weight_pos (x : X) (R : ℕ) (y : X) : 0 < G.weight x R y := exp_pos _

theorem weight_step {e : Bond X} (he : e ∈ G.edges) (x : X) (R : ℕ)
    {y : X} (hy : e.Touch y) :
    G.weight x R (Equiv.swap e.x e.y y) ≤ 2 * G.weight x R y := by
  have h : (G.dist x (Equiv.swap e.x e.y y) : ℝ) ≤ G.dist x y + (1:ℝ) := by
    rcases hy with rfl|rfl
    · rw [Equiv.swap_apply_left]
      exact_mod_cast (G.step x _ he).2
    rw [Equiv.swap_apply_right]
    exact_mod_cast (G.step x _ he).1
  have hs : exp (1/2) ≤ 2 := by
    rw [← neg_neg (1/2:ℝ),exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp (-(1/2:ℝ))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (G.weight_pos x R y).le)
  rw [weight,weight,← exp_add,exp_le_exp]
  linarith

variable {G} {q : ℝ} {edge : I → Bond X}

theorem Sweep.growth (hq : 0 ≤ q) (hs : q ≤ 1/128) {l : List I} (h : G.Sweep edge l)
    (x : X) (R : ℕ) {A : ℝ} (ha : 0 ≤ A) (z : X) :
    grow edge (fun _ => 2*q) l (fun y => A * G.weight x R y) z ≤
      exp (64*q) * A * G.weight x R z := by
  let hits (m : List I) (y : X) := (m.map fun i => ind ((edge i).Touch y)).sum
  let W (y : X) := A * G.weight x R y
  have hw (y : X) : 0 ≤ W y := mul_nonneg ha (G.weight_pos _ _ _).le
  have b (m : List I) (hh : ∀ y, hits m y ≤ 8) (hm : ∀ i ∈ m, edge i ∈ G.edges) (y : X) :
      grow edge (fun _ => 2*q) m W y ≤ (1+8*q*hits m y) * W y := by
    induction m generalizing y with
    | nil => simp [hits]
    | cons i m ih =>
      have eq (a : X) : hits (i::m) a = ind ((edge i).Touch a) + hits m a := by simp [hits]
      have hm' (a : X) : hits m a ≤ 8 := by
        have g := hh a
        rw [eq] at g
        exact (le_add_of_nonneg_left (ind_mem _).1).trans g
      have g := ih hm' (fun j hj => hm j (List.mem_cons_of_mem _ hj))
      rw [grow.cons,Bond.boost,eq]
      split
      case isFalse h => simpa [h] using g y
      rename_i ht
      rw [ind_true ht]
      let y' := Equiv.swap (edge i).x (edge i).y y
      have k : W y' ≤ 2 * W y := by
        unfold W y'
        rw [mul_left_comm 2]
        exact mul_le_mul_of_nonneg_left (G.weight_step (hm i (by simp)) x R ht) ha
      have b' : 1 + 8*q*hits m y' ≤ 2 := by nlinarith [hm' y']
      have a := (g y').trans (mul_le_mul_of_nonneg_right b' (hw _))
      have v : grow edge (fun _ => 2*q) m W y' ≤ 4*W y := by linarith
      exact (add_le_add (g y) (mul_le_mul_of_nonneg_left v (by positivity : (0:ℝ) ≤ 2*q))).trans_eq
        (by ring)
  refine (b l h.touch h.mem z).trans ?_
  rw [mul_assoc (exp (64*q))]
  apply mul_le_mul_of_nonneg_right _ (hw z)
  apply le_trans _ (add_one_le_exp _)
  have z' : hits l z ≤ 8 := h.touch _
  nlinarith

theorem growth (hq : 0 ≤ q) (hs : q ≤ 1/128) (L : List (List I))
    (h : ∀ l ∈ L, G.Sweep edge l) (x : X) (R : ℕ) (z : X) :
    grow edge (fun _ => 2*q) L.flatten (G.weight x R) z ≤
      exp (64*q*L.length) * G.weight x R z := by
  induction L generalizing z with
  | nil => simp
  | cons l L ih =>
    rw [List.flatten_cons,grow.append]
    have b := grow.mono (edge := edge) (r := fun _ => 2*q)
      (fun _ => by positivity) l (ih (fun j hj => h j (by simp [hj]))) z
    refine b.trans ((Sweep.growth hq hs (h l (by simp)) x R (exp_pos _).le z).trans_eq ?_)
    rw [← exp_add,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring_nf

def far (G : Ground X) (x : X) (R : ℕ) (y : X) := ind (R < G.dist x y)

def escape (G : Ground X) (edge : I → Bond X) (q : ℝ) (l : List I) (R : ℕ)
    (w : I → Bool) (x : X) :=
  grow edge (extra q w) l (G.far x R) x

theorem escape_nonneg (G : Ground X) (edge : I → Bond X) (hq : 0 ≤ q) (l : List I)
    (R : ℕ) (w : I → Bool) (x : X) : 0 ≤ G.escape edge q l R w x :=
  grow.nonneg (fun _ => add_nonneg hq (ind_mem _).1) l (fun _ => (ind_mem _).1) x

theorem escape_mean [DecidableEq I] [Fintype I] (p : I → Law Bool)
    (hp : ∀ i, (p i).mass true = q) (hq : 0 ≤ q) (hs : q ≤ 1/128)
    (L : List (List I)) (h : ∀ l ∈ L, G.Sweep edge l) (nd : L.flatten.Nodup)
    (x : X) (R : ℕ) {u : ℝ} (hu : 0 < u) (hr : 512*u ≤ R) (hb : L.length*q ≤ 2*u) :
    (joint p).E (fun w => G.escape edge q L.flatten R w x) ≤ 1/u := by
  have le (y : X) : G.far x R y ≤ G.weight x R y := by
    by_cases ht : R < G.dist x y
    · rw [far,ind_true ht,weight,one_le_exp_iff]
      have he : (R:ℝ) < G.dist x y := by exact_mod_cast ht
      linarith
    rw [far,ind_false ht]
    exact (G.weight_pos _ _ _).le
  unfold escape
  rw [grow.anneal edge q p hp L.flatten nd]
  refine (grow.mono (r := fun _ => 2*q) (fun _ => by positivity) _ le x).trans
    ((growth hq hs L h x R x).trans ?_)
  rw [weight,G.self,Nat.cast_zero,← exp_add]
  apply le_trans (b := exp (-u))
  · rw [exp_le_exp]
    linarith
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le hu (by linarith [add_one_le_exp u])

end Ground
end Toth34

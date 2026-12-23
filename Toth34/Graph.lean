module

public import Toth34.Dirichlet

/-! Spatial geometry used in a single sweep. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34

structure Ground (X : Type) where
  edges : Finset (Bond X)
  dist : X → X → ℕ
  self : ∀ x, dist x x = 0
  step : ∀ x, ∀ e ∈ edges, dist x e.x ≤ dist x e.y + 1 ∧ dist x e.y ≤ dist x e.x + 1
  degree : ∀ x, (edges.filter (fun e => e.Touch x)).card ≤ 8

variable {I X : Type} [DecidableEq X]

namespace Ground
variable (G : Ground X)

def energy (O : Finset X) (f : X → ℝ) := ∑ e ∈ G.edges, e.cost O f

theorem nonneg (O : Finset X) (f : X → ℝ) : 0 ≤ G.energy O f :=
  sum_nonneg fun e _ => e.cost_nonneg _ _

def Sweep (edge : I → Bond X) (l : List I) : Prop := (l.map edge).Perm G.edges.toList

variable {G} {edge : I → Bond X} {l : List I}

omit [DecidableEq X] in
theorem Sweep.sum {Y : Type} [AddCommMonoid Y] (h : G.Sweep edge l) (f : Bond X → Y) :
    (l.map fun i => f (edge i)).sum = ∑ e ∈ G.edges, f e := by
  rw [← Finset.sum_map_toList]
  have t := (List.Perm.map f h).sum_eq
  simpa [List.map_map,Function.comp_def] using t

omit [DecidableEq X] in
theorem Sweep.mem (h : G.Sweep edge l) (i : I) (hi : i ∈ l) : edge i ∈ G.edges :=
  mem_toList.mp (List.Perm.mem_iff h |>.mp (List.mem_map.mpr ⟨i,hi,rfl⟩))

omit [DecidableEq X] in
theorem Sweep.rev (h : G.Sweep edge l) : G.Sweep edge l.reverse := by
  rw [Sweep,List.map_reverse]
  exact (List.reverse_perm _).trans h

omit [DecidableEq X] in
theorem Sweep.length (h : G.Sweep edge l) : l.length = G.edges.card := by
  simpa using List.Perm.length_eq h

omit [DecidableEq X] in
theorem Sweep.touch (h : G.Sweep edge l) (x : X) :
    (l.map fun i => ind ((edge i).Touch x)).sum ≤ 8 := by
  rw [h.sum (fun e => ind (e.Touch x))]
  have g : ∑ e ∈ G.edges, ind (e.Touch x) =
      ((G.edges.filter fun e => e.Touch x).card : ℝ) := by
    rw [← sum_boole]
    exact sum_congr rfl fun e _ => by by_cases he : e.Touch x <;> simp [he]
  rw [g]
  exact_mod_cast G.degree x

theorem Sweep.loss [Fintype X] {H : Heat I X} (h : G.Sweep H.edge l) (f : X → ℝ)
    (O : Finset X) (q : ℝ) (hq : 0 ≤ q) (hs : q ≤ 1/2) (hl : G.edges.card * q ≤ 1)
    (ht : ∀ i ∈ l, H.t i = if (H.edge i).x ∉ O ∧ (H.edge i).y ∉ O then q else 0) :
    q * G.energy O f ≤ 10 * (sq f - sq (H.run l f)) := by
  have e := H.sum_cost l f O q hq hs (by rwa [h.length]) ht
  rw [h.sum (fun e => e.cost O f),h.length] at e
  exact e.trans (mul_le_mul_of_nonneg_right (by linarith)
    (sub_nonneg.mpr (H.contraction l f)))

end Ground
end Toth34

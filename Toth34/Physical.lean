module

public import Toth34.MeshOrder
public import Toth34.Bridge

/-! Identify the discrete pair observable with a Bernoulli clock approximation on the given torus. -/

@[expose] public section
noncomputable section

open Classical Function Finset Filter Topology
namespace Toth34.Torus

open Readers Slots

set_option synthInstance.maxSize 512

abbrev Point (d L : ℕ) := ↥(sites d L)
abbrev Link (d L : ℕ) := ↥(bonds d L)
abbrev Indices (d L : ℕ) (s : ℝ) (n : ℕ) := Inputs s (bonds d L) n

instance hasPoint (d L : ℕ) : Nonempty (Point d L) :=
  (card_pos.mp (sites_card_pos d L)).to_subtype

variable {d L : ℕ}

def bond (e : Link d L) : Bond (Point d L) where
  x := ⟨e.val.1,bonds_mem.mp e.property⟩
  y := ⟨endpoint L e.val,lands e.property⟩
  ne := by
    intro h
    have eq : e.val.1 = endpoint L e.val := congrArg Subtype.val h
    have he := advances e.property
    rw [eq] at he
    omega

theorem bond_inj : Injective (bond (d := d) (L := L)) := by
  intro a b h
  exact Subtype.ext (unique_dir a.property
    (congrArg Subtype.val (congrArg Bond.x h)) (congrArg Subtype.val (congrArg Bond.y h)))

def net (d L : ℕ) : Finset (Bond (Point d L)) := univ.image bond

theorem cycle_edges (d L : ℕ) :
    ((sweep (bonds d L)).map bond).Perm (net d L).toList := by
  rw [List.perm_ext_iff_of_nodup ((sweep_nd _).map bond_inj) (nodup_toList _)]
  simp [net]

theorem spatial_swap (e : Link d L) (x : Point d L) :
    (Equiv.swap (bond e).x (bond e).y x).val =
      Equiv.swap e.val.1 (endpoint L e.val) x.val := by
  by_cases a : x = (bond e).x
  · subst x; rw [Equiv.swap_apply_left]; exact (Equiv.swap_apply_left _ _).symm
  by_cases b : x = (bond e).y
  · subst x; rw [Equiv.swap_apply_right]; exact (Equiv.swap_apply_right _ _).symm
  rw [Equiv.swap_apply_of_ne_of_ne a b,Equiv.swap_apply_of_ne_of_ne
    (show x.val ≠ e.val.1 from fun h => a (Subtype.ext h))
    (show x.val ≠ endpoint L e.val from fun h => b (Subtype.ext h))]

variable (d L) (s : ℝ) (n : ℕ)

def clockSchedule (hd : 0 < d) : Schedule (Indices d L s n) (Point d L) where
  order := serial s (bonds d L) n
  edge i := bond i.2.1
  nonempty := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (bonds d L).card by
      rw [(sizes d L).2]; positivity)
    exact List.length_pos_of_mem (serial_mem _ _ _ (⟨0,by simp [pieces]⟩,⟨e,he⟩,0))
  nodup := serial_nd _ _ _
  all := serial_mem _ _ _

theorem clock_windows (hd : 0 < d) {G : Ground (Point d L)} (h : G.edges = net d L)
    {m : ℕ} (hm : 2*m ≤ slots s n) : Windows (clockSchedule d L s n hd).circuit G m := by
  apply Schedule.windows _ _ (show ((sweep (bonds d L)).map bond).Perm G.edges.toList by
    rw [h]; exact cycle_edges _ _) _ hm
  exact const_order _ _ _ bond

theorem enact (hd : 0 < d) (w : Indices d L s n → Bool) (x : Point d L) :
    ((clockSchedule d L s n hd).spatial w x).val =
      Period.transact (endpoint L) (concatenate s (approx s (bonds d L) n w)) x.val := by
  rw [serial_read,Schedule.spatial,Period.transact]
  let C := (clockSchedule d L s n hd).circuit
  suffices ∀ l : List (Indices d L s n), ∀ x : Point d L,
      (l.foldl (fun y i => C.action w i y) x).val =
      ((l.filter w).map (fun i => i.2.1.val)).foldl
        (fun y e => Equiv.swap e.1 (endpoint L e) y) x.val from this _ _
  intro l
  induction l with
  | nil => intro x; rfl
  | cons i l ih =>
    intro x
    rw [List.foldl_cons,ih]
    cases h : w i
    · simp [h,Circuit.action]
    simp only [h,Circuit.action,ite_true,List.filter_cons_of_pos,List.map_cons,List.foldl_cons]
    rw [show C.edge i = bond i.2.1 from rfl,spatial_swap]

def observable (w : Words d s) : ℝ :=
  pairMass (sites d L) (Period.transact (endpoint L) (concatenate s w))

theorem actual (hd : 0 < d) :
    Slots.trial s (bonds d L) n (observable d L s) =
    let S := clockSchedule d L s n hd
    let p := prior s (bonds d L) (bin n)
    (joint p).E (S.circuit.deck p).paired := by
  apply Law.congr
  intro w
  rw [Schedule.paired_eq]
  exact (pairMass_subtype _ _ _ (enact d L s n hd w)).symm

theorem convergence :
    Tendsto (fun n => Slots.trial s (bonds d L) n (observable d L s))
      atTop (𝓝 (pairProb d s L)) := by
  have h (w : Words d s) : |observable d L s w| ≤ 1 := by
    unfold observable
    rw [abs_of_nonneg (pairMass_mem _ _).1]
    exact (pairMass_mem _ _).2
  have a (ω : Sample d) : observable d L s (record s (bonds d L) ω) =
      pairMass (sites d L) (box s L ω) := by
    have eq : concatenate s (record s (bonds d L) ω) =
        Period.ordered (bonds d L) (pieces s) ω := by
      rw [Period.ordered,← layers_order s,List.flatMap_map]
      rfl
    rw [observable,eq]
    exact congrArg _ (funext (Period.torus_action s L ω)).symm
  simp only [pairProb]
  have t := bounded_trial_limit s (bonds d L) _ h
  simp_rw [a] at t
  exact t

end Toth34.Torus

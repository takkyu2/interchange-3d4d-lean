module

public import Toth34.Covering

/-! Both orientations of a coordinate direction at each vertex, without double counting. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

open Torus
variable {d L : ℕ}

def outgoing (x : Point d L) (i : Fin d) : Link d L :=
  ⟨(x.val,i),bonds_mem.mpr x.property⟩

theorem forward (u : Coord d) (i : Fin d) :
    (bond (outgoing (project L u) i)).y = project L (bump u i 1) := by
  let x := project L u
  let e := outgoing x i
  rw [← canonical_project (bond e).y]
  apply same.mpr
  intro j
  change endpoint L (x.val,i) j ≡ bump u i 1 j [ZMOD (L:ℤ)+3]
  by_cases h : j = i
  case neg =>
    rw [bump_ne _ h]
    simpa [endpoint,h,x,project] using residue L (u j)
  subst j
  simp only [endpoint,ite_true,bump_same]
  have hx : x.val i ≡ u i [ZMOD (L:ℤ)+3] := residue L _
  refine Int.ModEq.trans ?_ (hx.add_right 1)
  unfold nextCoord
  split
  · rename_i he
    rw [he,Int.modEq_iff_dvd]
    exact ⟨1,by unfold hi; ring⟩
  exact Int.ModEq.refl _

theorem lands_step (x : Point d L) (i : Fin d) :
    (bond (outgoing x i)).y = project L (bump x.val i 1) := by
  simpa using (forward (L := L) x.val i)

def predecessor (x : Point d L) (i : Fin d) := project L (bump x.val i (-1))

theorem minus (u : Coord d) (i : Fin d) :
    predecessor (project L (bump u i 1)) i = project L u := by
  apply same.mpr
  intro j
  have h := residue L (bump u i 1 j)
  by_cases e : j = i
  · subst j
    simpa [bump_same,project] using h.add_right (-1)
  simpa [bump_ne _ e,project] using h

theorem recover (e : Link d L) : outgoing (bond e).x e.val.2 = e := by
  apply Subtype.ext; rfl

theorem incoming (e : Link d L) : predecessor (bond e).y e.val.2 = (bond e).x := by
  have h (x : Point d L) (i : Fin d) :
      predecessor (bond (outgoing x i)).y i = x := by
    rw [lands_step,minus,canonical_project]
  simpa only [recover] using h (bond e).x e.val.2

theorem degree (hd : d ≤ 4) (x : Point d L) :
    ((net d L).filter (fun e => e.Touch x)).card ≤ 8 := by
  let A := univ.image fun i => bond (outgoing x i)
  let B := univ.image fun i => bond (outgoing (predecessor x i) i)
  have h : (net d L).filter (fun e => e.Touch x) ⊆ A ∪ B := by
    intro b hb
    obtain ⟨he,hx⟩ := mem_filter.mp hb
    obtain ⟨e,_,rfl⟩ := mem_image.mp he
    rcases hx with rfl|rfl
    · exact mem_union_left _ (mem_image.mpr ⟨e.val.2,mem_univ _,by rw [recover]⟩)
    exact mem_union_right _ (mem_image.mpr ⟨e.val.2,mem_univ _,by rw [incoming,recover]⟩)
  have a : A.card ≤ d := card_image_le.trans (by simp)
  have b : B.card ≤ d := card_image_le.trans (by simp)
  exact (card_le_card h).trans ((card_union_le _ _).trans (by omega))

theorem gap_forward (x : Point d L) (u : Coord d) (i : Fin d) :
    gap x (project L (bump u i 1)) ≤ gap x (project L u) + 1 := by
  obtain ⟨z,hz,hc⟩ := Nat.find_spec (possible x (project L u))
  apply Nat.find_min'
  refine ⟨bump z i 1,?_,hc.tri (close_bump _ _ (by simp))⟩
  rw [← forward,← forward,hz]

theorem gap_step (x : Point d L) (e : Bond (Point d L)) (h : e ∈ net d L) :
    gap x e.x ≤ gap x e.y + 1 ∧ gap x e.y ≤ gap x e.x + 1 := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp h
  have f := gap_forward (L := L) x (bond e).x.val e.val.2
  rw [← lands_step,canonical_project,recover] at f
  refine ⟨?_,f⟩
  obtain ⟨z,hz,hc⟩ := Nat.find_spec (possible x (bond e).y)
  apply Nat.find_min'
  refine ⟨bump z e.val.2 (-1),?_,hc.tri (close_bump _ _ (by simp))⟩
  rw [← incoming e]
  apply same.mpr
  intro j
  have g := same.mp (hz.trans (canonical_project _).symm) j
  by_cases a : j = e.val.2
  · subst j; simp only [bump_same]; exact g.add_right _
  simp only [bump_ne _ a]
  exact g

def ground (d L : ℕ) (hd : d ≤ 4) : Ground (Point d L) where
  edges := net d L
  dist := gap
  self x := Nat.eq_zero_of_le_zero (Nat.find_min' (possible x x)
    ⟨x.val,canonical_project x,Close.refl _ _⟩)
  step := gap_step
  degree := degree hd

def chart (d L : ℕ) (hd : d ≤ 4) : Chart d (L+3) (ground d L hd) where
  proj := project _
  root := Subtype.val
  repr := canonical_project
  height := centered
  project := gap_le
  lift u y _ := lifted u y
  short := short_lift
  edge u i := ⟨_,mem_image.mpr ⟨outgoing (project _ u) i,mem_univ _,rfl⟩,rfl,forward _ _⟩
  volume := (Fintype.card_coe _).trans (sizes d L).1

end Toth34.Grid

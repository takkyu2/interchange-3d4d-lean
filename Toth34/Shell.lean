module

public import Toth34.Charge

/-! At most five faulty vertices leave one of six rays and one of six shells intact. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

variable {d N : ℕ} {X : Type} [DecidableEq X] [Fintype X] {G : Ground X} {B r s : ℕ}
  {u v w y : Coord d}

def Shell (u : Coord d) (r : ℕ) (v : Coord d) :=
  Close r u v ∧ ∃ i, |u i - v i| = (r:ℤ)

theorem Shell.unique (a : Shell u r v) (b : Shell u s v) : r = s := by
  obtain ⟨h,i,e⟩ := a
  obtain ⟨g,k,f⟩ := b
  have := g i
  have := h k
  omega

def Ray (v : Coord d) (a : Fin d × Bool) (w : Coord d) :=
  (if a.2 then v a.1 < w a.1 else w a.1 < v a.1) ∧ ∀ k, k ≠ a.1 → v k = w k

theorem Ray.unique {a b : Fin d × Bool} (p : Ray v a w) (q : Ray v b w) : a = b := by
  rcases a with ⟨i,e⟩
  rcases b with ⟨j,f⟩
  simp only [Ray] at p q
  have eq : i = j := by
    by_contra h
    have g := q.2 _ h
    have := p.1
    split at this <;> omega
  subst j
  cases e <;> cases f <;> simp at p q ⊢ <;> omega

theorem ray_end (hy : Close 2 u y) (hr : 4 ≤ r) (a : Fin d × Bool) :
    ∃ w, Shell u r w ∧ (∀ k, k ≠ a.1 → y k = w k) ∧
      ∀ z, Box y w z → z = y ∨ Ray y a z := by
  rcases a with ⟨i,b⟩
  let w := update y i (if b then u i + r else u i - r)
  have wi : w i = (if b then u i + r else u i - r) := by simp [w]
  have we (k : Fin d) (hk : k ≠ i) : y k = w k := by simp [w,hk]
  have sh : |u i - w i| = (r:ℤ) := by
    rw [wi]; split <;> simp
  have hc : Close r u w := by
    intro k
    by_cases e : k = i
    · subst k; exact sh.le
    rw [← we k e]; exact hy.mono (by omega : 2 ≤ r) k
  refine ⟨w,⟨hc,i,sh⟩,we,?_⟩
  intro z hz
  have ze (k) (hk : k ≠ i) : y k = z k := (hz.eq (we k hk)).symm
  by_cases zi : z i = y i
  · left; ext k
    by_cases h : k = i
    · subst k; exact zi
    exact (ze k h).symm
  right
  refine ⟨?_,ze⟩
  have l := hz i
  have e := abs_le.mp (hy i)
  cases b <;> simp at wi ⊢ <;> omega

namespace Chart

variable {C : Chart d N G} {O : Finset X}

theorem Clear.avoid (h : C.Clear B O 0 u) (hn : 32 < N)
    {ι : Type} [Fintype ι] (hi : 6 ≤ Fintype.card ι) (P : ι → Coord d → Prop)
    (hd : ∀ {i k z}, P i z → P k z → i = k) :
    ∃ i, ∀ z, Close 16 u z → P i z → C.proj z ∉ O := by
  by_contra! bad
  choose z hz hp ho using bad
  let T := ((cube u 16).image C.proj) ∩ O
  have he : ∀ i, C.proj (z i) ∈ T := fun i =>
    mem_inter.mpr ⟨mem_image.mpr ⟨_,in_cube.mpr (hz i),rfl⟩,ho i⟩
  have hT : T.card < (univ : Finset ι).card := by rw [card_univ]; exact h.base.trans_le hi
  obtain ⟨i,_,k,_,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hT
    (f := fun i => C.proj (z i)) (fun i _ => he i)
  have e := C.short (by omega : 16+16<N) ((hz i).symm.tri (hz k)) eq
  exact ne (hd (hp i) (e.symm ▸ hp k))

theorem Clear.shell (h : C.Clear B O 0 u) (hn : 32 < N) :
    ∃ r : ℕ, 4 ≤ r ∧ r ≤ 9 ∧ ∀ z, Shell u r z → C.proj z ∉ O := by
  obtain ⟨i,e⟩ := h.avoid hn (ι := Fin 6) (by simp) (fun i => Shell u (i.val+4))
    (fun p q => Fin.ext (Nat.add_right_cancel (Shell.unique p q)))
  refine ⟨i.val+4,by omega,by omega,?_⟩
  exact fun z hz => e z (hz.1.mono (by omega)) hz

theorem Clear.ray (h : C.Clear B O 0 u) (hn : 32 < N) (hd : 3 ≤ d) (y : Coord d) :
    ∃ a, ∀ z, Close 16 u z → Ray y a z → C.proj z ∉ O := by
  exact h.avoid hn (by simp; omega) (Ray y) (fun a b => Ray.unique a b)

variable (C O)

def pick (u : Coord d) : Coord d :=
  if C.proj u ∉ O then u
  else if h : ∃ z, Close 1 u z ∧ C.proj z ∉ O then h.choose else u

theorem pick_free (h : C.proj u ∉ O) : C.pick O u = u := by simp [pick,h]

variable {C O}

theorem Clear.pick (h : C.Clear B O 0 u) (hn : 32 < N) (hd : 3 ≤ d) :
    Close 1 u (C.pick O u) ∧ C.proj (C.pick O u) ∉ O := by
  have a : ∃ z, Close 1 u z ∧ C.proj z ∉ O := by
    have hi : 6 ≤ Fintype.card (cube u 1) := by
      rw [Fintype.card_coe,cube_card]
      exact le_trans (by decide : 6 ≤ 3^3) (Nat.pow_le_pow_right (by decide) hd)
    obtain ⟨i,e⟩ := h.avoid hn hi (fun i z => z = i.val)
      (fun p q => Subtype.ext (p.symm.trans q))
    have g := in_cube.mp i.property
    exact ⟨i.val,g,e _ (g.mono (by decide)) rfl⟩
  unfold Chart.pick
  split
  · exact ⟨Close.refl _ _,by assumption⟩
  exact a.choose_spec

def peak (u : Coord d) (r : ℕ) : Coord d := fun i => u i + r

theorem Clear.to_peak (h : C.Clear B O 0 u) (hn : 32 < N) (hd : 3 ≤ d) (hu : d ≤ 4)
    (hr : 4 ≤ r) (hr' : r ≤ 9) (hs : ∀ z, Shell u r z → C.proj z ∉ O)
    (hy : Close 2 u y) (e : C.proj y ∉ O) (f : X → ℝ) :
    |f (C.proj y) - f (C.proj (peak u r))| ≤
      128 * Real.sqrt (charge G O f (C.proj u) 20) := by
  obtain ⟨a,ha⟩ := h.ray hn hd y
  obtain ⟨z,hz,he,hb⟩ := ray_end hy hr a
  let D := Real.sqrt (charge G O f (C.proj u) 20)
  have dp : 0 ≤ D := Real.sqrt_nonneg _
  have g := C.local_gradient O f u 20
  have t : |f (C.proj y) - f (C.proj z)| ≤ 18 * D := by
    have b := g.line dp a.1 (hy.symm.extend hz.1 (by omega : 2+r ≤ 18)) he
    norm_num at b
    apply b
    intro w hw
    have hc := hw.inside (hy.mono (by omega : 2 ≤ r)) hz.1
    refine ⟨hc.mono (by omega),?_⟩
    rcases hb w hw with rfl|ray
    · exact e
    exact ha _ (hc.mono (by omega)) ray
  have pm (k : Fin d) : |u k - peak u r k| = (r:ℤ) := by simp [peak]
  have pc : Close r u (peak u r) := fun k => (pm k).le
  obtain ⟨i,hi⟩ := hz.2
  obtain ⟨k,hk⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (Fin d) by simp; omega) i
  have b := g.faces dp (hz.1.symm.extend pc (by omega : r+r ≤ 18)) hk
  have q : |f (C.proj z) - f (C.proj (peak u r))| ≤ d * (18 * D) := by
    norm_num at b
    apply b
    intro w hw hf
    have hc := hw.inside hz.1 pc
    refine ⟨hc.mono (by omega),hs w ⟨hc,?_⟩⟩
    rcases hf with e|e
    · exact ⟨i,by rwa [e]⟩
    exact ⟨k,by rw [e,pm]⟩
  refine (abs_sub_le _ (f (C.proj z)) _).trans ((add_le_add t q).trans ?_)
  change 18*D + d*(18*D) ≤ 128*D
  nlinarith [show (d:ℝ) ≤ 4 by exact_mod_cast hu]

theorem base_diff (h : C.Clear B O 0 u) (hn : 32 < N) (hd : 3 ≤ d) (hu : d ≤ 4)
    (hv : C.Clear B O 0 v) (hc : Close 1 u v) (f : X → ℝ) :
    |f (C.proj (C.pick O u)) - f (C.proj (C.pick O v))| ≤
      256 * Real.sqrt (C.atBlock B O f 0 u) := by
  obtain ⟨r,hr,hr',hs⟩ := h.shell hn
  obtain ⟨ga,fa⟩ := h.pick hn hd
  obtain ⟨gb,fb⟩ := hv.pick hn hd
  have t := h.to_peak hn hd hu hr hr' hs (ga.mono (by decide : 1 ≤ 2)) fa f
  have b := h.to_peak hn hd hu hr hr' hs (hc.tri gb) fb f
  rw [abs_sub_comm] at b
  refine (abs_sub_le _ (f (C.proj (peak u r))) _).trans ((add_le_add t b).trans_eq ?_)
  simp only [atBlock,loc,pow_zero,dil_one,mul_one]
  ring

end Chart
end Toth34.Grid

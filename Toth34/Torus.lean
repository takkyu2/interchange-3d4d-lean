module

public import Toth34.PeriodWords
public import Toth34.Limits

/-!
# Translations of the simple torus

The interval rotations and the word argument adapt Toth/TorusEdges.lean
and Toth/Publication.lean in square-interchange-lean (Apache-2.0).
-/

@[expose] public section
noncomputable section

open Classical Function MeasureTheory Filter Topology
open scoped ENNReal

namespace Toth34.Torus

variable {dim L : ℕ} {x y : Site dim} {e f : Edge dim}

theorem sites_mem : x ∈ sites dim L ↔ ∀ i, lo L ≤ x i ∧ x i ≤ hi L := by
  simp [sites, Fintype.mem_piFinset]

theorem bonds_mem : e ∈ bonds dim L ↔ e.1 ∈ sites dim L := by simp [bonds]

theorem sizes (dim L : ℕ) :
    (sites dim L).card = (L+3)^dim ∧ (bonds dim L).card = (L+3)^dim * dim := by
  have k : (Finset.Icc (lo L) (hi L)).card = L+3 := by
    rw [Int.card_Icc,hi]
    omega
  simp [sites,bonds,Finset.card_product,Fintype.card_piFinset,k]

theorem sites_card_pos (dim L : ℕ) : 0 < (sites dim L).card := by
  rw [(sizes dim L).1]
  positivity

def along (L : ℕ) (x y : Site dim) : Prop :=
  ∃ i, (y i - x i = 1 ∨ x i - y i = (L:ℤ)+2) ∧ ∀ j, j ≠ i → y j = x j

def adjacent (L : ℕ) (x y : Site dim) : Prop :=
  ∃ i, (|y i - x i| = 1 ∨ |y i - x i| = (L:ℤ)+2) ∧ ∀ j, j ≠ i → y j = x j

theorem directions : adjacent L x y ↔ along L x y ∨ along L y x := by
  unfold adjacent along
  constructor
  · rintro ⟨i, a, h⟩
    simp only [abs_eq_max_neg,max_def] at a
    by_cases q : y i - x i = 1 ∨ x i - y i = (L:ℤ)+2
    · exact .inl ⟨i,q,h⟩
    exact .inr ⟨i,by split_ifs at a <;> omega,fun j hj => (h j hj).symm⟩
  rintro (⟨i,a,h⟩|⟨i,a,h⟩)
  · exact ⟨i,by simp only [abs_eq_max_neg,max_def]; split_ifs <;> omega,h⟩
  exact ⟨i,by simp only [abs_eq_max_neg,max_def]; split_ifs <;> omega,
    fun j hj => (h j hj).symm⟩

theorem asymmetric (h : along L x y) : ¬along L y x := by
  obtain ⟨i,a,_⟩ := h
  rintro ⟨j,b,h⟩
  by_cases he : i = j
  · subst j; omega
  have := h i he
  omega

theorem lands (h : e ∈ bonds dim L) : endpoint L e ∈ sites dim L := by
  apply sites_mem.mpr
  intro i
  have a := sites_mem.mp (bonds_mem.mp h) i
  unfold endpoint nextCoord hi at *
  split_ifs <;> omega

theorem advances (h : e ∈ bonds dim L) :
    endpoint L e e.2 - e.1 e.2 = 1 ∨ e.1 e.2 - endpoint L e e.2 = (L:ℤ)+2 := by
  have a := sites_mem.mp (bonds_mem.mp h) e.2
  simp only [endpoint, ↓reduceIte, nextCoord]
  split_ifs <;> unfold hi at * <;> omega

theorem represents (h : e ∈ bonds dim L) : along L e.1 (endpoint L e) :=
  ⟨e.2, advances h, fun j hj => by simp [endpoint,hj]⟩

theorem realize (hx : x ∈ sites dim L) (hy : y ∈ sites dim L) (h : along L x y) :
    ∃ e ∈ bonds dim L, e.1 = x ∧ endpoint L e = y := by
  obtain ⟨i,a,k⟩ := h
  refine ⟨(x,i),bonds_mem.mpr hx,rfl,?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    have r := sites_mem.mp hx i
    have t := sites_mem.mp hy i
    simp only [endpoint,↓reduceIte,nextCoord]
    unfold hi at *
    split <;> omega
  simp [endpoint, hj, k j hj]

theorem unique_dir (h : e ∈ bonds dim L) (u : e.1 = f.1)
    (v : endpoint L e = endpoint L f) : e = f := by
  apply Prod.ext u
  by_contra ne
  have a := advances h
  rw [v] at a
  simp only [endpoint,ne,↓reduceIte, u] at a
  omega

def joins (L : ℕ) (e : Edge dim) (x y : Site dim) : Prop :=
  e ∈ bonds dim L ∧ ((e.1 = x ∧ endpoint L e = y) ∨ (e.1 = y ∧ endpoint L e = x))

theorem joins_unique (a : joins L e x y) (b : joins L f x y) : e = f := by
  have ne := asymmetric (represents a.1)
  have k := represents b.1
  rcases a with ⟨he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    rcases b with ⟨hf,⟨u,v⟩|⟨u,v⟩⟩
  · exact unique_dir he u.symm v.symm
  · exact False.elim (ne (by rwa [u,v] at k))
  · exact False.elim (ne (by rwa [u,v] at k))
  exact unique_dir he u.symm v.symm

/-- There is exactly one clock per adjacent unordered pair, including at the seams. -/
theorem simple (hx : x ∈ sites dim L) (hy : y ∈ sites dim L) :
    adjacent L x y ↔ ∃! e, joins L e x y := by
  rw [directions]
  constructor
  · rintro (h|h)
    · obtain ⟨e,r,t⟩ := realize hx hy h
      have p : joins L e x y := ⟨r,.inl t⟩
      exact ⟨e,p,fun _ q => joins_unique q p⟩
    obtain ⟨e,r,t⟩ := realize hy hx h
    have p : joins L e x y := ⟨r,.inr t⟩
    exact ⟨e,p,fun _ q => joins_unique q p⟩
  rintro ⟨e,⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩,_⟩
  · exact .inl (represents k)
  exact .inr (represents k)

theorem run_outside (h : x ∉ sites dim L) {w : List (Tick dim)} (hw : ∀ t ∈ w, t.1 ∈ bonds dim L) :
    run (endpoint L) w x = x := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    have k := hw t (List.mem_cons_self ..)
    have u : x ≠ t.1.1 := fun e => h (e.symm ▸ bonds_mem.mp k)
    have v : x ≠ endpoint L t.1 := fun e => h (e.symm ▸ lands k)
    unfold run
    rw [List.foldl_cons,Equiv.swap_apply_of_ne_of_ne u v]
    exact ih fun _ j => hw _ (List.mem_cons_of_mem _ j)

/-- The deterministic rule gives a permutation with support inside the representatives. -/
theorem permutation (s : ℝ) (L : ℕ) (ω : (Sample dim)) :
    Bijective (box s L ω) ∧ ∀ x ∉ sites dim L, box s L ω x = x := by
  unfold box
  generalize List.range (pieces s) = is
  induction is using List.reverseRecOn with
  | nil => exact ⟨bijective_id,fun _ _ => rfl⟩
  | append_singleton is i ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨(run_bijective ..).comp ih.1,fun x hx => ?_⟩
    rw [ih.2 x hx]
    exact run_outside hx fun _ ht => (mem_word.mp ht).1

open Period

variable {a z : ℤ}

/-- A cyclic translation, extended by the identity off the interval. -/
def turn (L : ℕ) (a z : ℤ) :=
  if lo L ≤ z ∧ z ≤ hi L then
    if z+a ≤ hi L then z+a else z+a-(L+3)
  else z

theorem turn_mem (ha : 0 ≤ a ∧ a ≤ L+3) :
    (lo L ≤ turn L a z ∧ turn L a z ≤ hi L) ↔ lo L ≤ z ∧ z ≤ hi L := by
  unfold turn hi
  split_ifs <;> omega

theorem turn_back {b : ℤ} (ha : 0 ≤ a ∧ a ≤ L+3) (hb : a+b = L+3) :
    turn L b (turn L a z) = z := by
  have hh := turn_mem (z := z) ha
  by_cases h : lo L ≤ z ∧ z ≤ hi L
  · rw [turn,ite_eq_left (hh.mpr h)]
    unfold turn hi at *
    split_ifs <;> omega
  rw [turn,ite_eq_right (mt hh.mp h),turn,ite_eq_right h]

theorem turn_next (ha : 0 ≤ a ∧ a ≤ L+3) (hz : lo L ≤ z ∧ z ≤ hi L) :
    turn L a (nextCoord L z) = nextCoord L (turn L a z) := by
  have hn : lo L ≤ nextCoord L z ∧ nextCoord L z ≤ hi L := by
    unfold nextCoord hi at *
    split <;> omega
  rw [turn,ite_eq_left hn,turn,ite_eq_left hz]
  unfold nextCoord hi at *
  split_ifs <;> omega

def rotation (L : ℕ) (a : ℤ) (ha : 0 ≤ a ∧ a ≤ L+3) : Equiv.Perm ℤ where
  toFun := turn L a
  invFun := turn L (L+3-a)
  left_inv _ := turn_back ha (by omega)
  right_inv _ := turn_back (by omega) (by omega)

theorem to_coordinate (h : lo L ≤ z ∧ z ≤ hi L) :
    ∃ p : Equiv.Perm ℤ, p 0 = z ∧
      (∀ t, (lo L ≤ p t ∧ p t ≤ hi L) ↔ lo L ≤ t ∧ t ≤ hi L) ∧
      ∀ t, (lo L ≤ t ∧ t ≤ hi L) → p (nextCoord L t) = nextCoord L (p t) := by
  let a := if z < 0 then z+(L+3) else z
  have ha : 0 ≤ a ∧ a ≤ L+3 := by unfold a; unfold hi lo at h; split <;> omega
  refine ⟨rotation L a ha,?_,fun _ => turn_mem ha,fun _ => turn_next ha⟩
  change turn L a 0 = z
  unfold turn a hi lo at *
  split_ifs <;> omega

def bondMap (p : Equiv.Perm (Site dim)) : Equiv.Perm (Edge dim) := p.prodCongr (Equiv.refl _)

structure Translation (L : ℕ) (p : Equiv.Perm (Site dim)) : Prop where
  mem_bonds : ∀ e, bondMap p e ∈ Toth34.bonds dim L ↔ e ∈ Toth34.bonds dim L
  endpt : ∀ e ∈ Toth34.bonds dim L, p (endpoint L e) = endpoint L (bondMap p e)

theorem move_origin (hx : x ∈ sites dim L) : ∃ p : Equiv.Perm (Site dim), p 0 = x ∧ Translation L p := by
  choose r h m a using fun i => to_coordinate (sites_mem.mp hx i)
  let p := Equiv.piCongrRight r
  refine ⟨p, funext fun i => h i, ?_, ?_⟩
  · intro e
    rw [bonds_mem,bonds_mem,sites_mem,sites_mem]
    exact forall_congr' fun i => m i _
  intro e he
  funext i
  change r i (endpoint L e i) = endpoint L (p e.1,e.2) i
  by_cases hi : i = e.2
  · simp only [endpoint, hi, ↓reduceIte]
    exact a e.2 _ (sites_mem.mp (bonds_mem.mp he) e.2)
  simp [endpoint,hi,p]

def longFraction (L : ℕ) (π : Site dim → Site dim) (k : ℕ) : ℝ :=
  (((sites dim L).filter fun x => Long π x k).card : ℝ) / (sites dim L).card

variable {p : Equiv.Perm (Site dim)}

/-- Relabeling a supported word conjugates its permutation. -/
theorem Translation.conjugates (h : Translation L p) {w : List (Edge dim)}
    (hw : ∀ e ∈ w, e ∈ bonds dim L) :
    Semiconj p (transact (endpoint L) w) (transact (endpoint L) (w.map (bondMap p))) := by
  intro u
  induction w generalizing u with
  | nil => rfl
  | cons e w ih =>
    have he := hw e (List.mem_cons_self ..)
    have hf : p (Equiv.swap e.1 (endpoint L e) u) =
        Equiv.swap (bondMap p e).1 (endpoint L (bondMap p e)) (p u) := by
      rw [← h.endpt e he,show (bondMap p e).1 = p e.1 from rfl]
      simp only [Equiv.swap_apply_def,p.injective.eq_iff,apply_ite p]
    simp only [transact,List.map_cons,List.foldl_cons,← hf]
    exact ih (fun _ k => hw _ (List.mem_cons_of_mem e k)) _

theorem Translation.long_iff (h : Translation L p) {w : List (Edge dim)}
    (hw : ∀ e ∈ w, e ∈ bonds dim L) (u : (Site dim)) (k : ℕ) :
    Long (transact (endpoint L) (w.map (bondMap p))) (p u) k ↔
    Long (transact (endpoint L) w) u k := by
  unfold Long
  simp only [Ne,← (h.conjugates hw).iterate_right _ u,p.injective.eq_iff]

theorem remap_fiber (p : Equiv.Perm (Site dim)) (w v : List (Edge dim)) :
    v.map (bondMap p) = w ↔ v = w.map (bondMap p).symm := by
  constructor
  · rintro rfl
    simp [List.map_map,Function.comp_def]
  · rintro rfl
    simp [List.map_map,Function.comp_def]

theorem Translation.fiber (h : Translation L p) (s : ℝ) (n : ℕ) (w : List (Edge dim)) :
    law dim s {ω | (ordered (bonds dim L) n ω).map (bondMap p) = w} =
    law dim s {ω | ordered (bonds dim L) n ω = w} := by
  by_cases hw : ∀ e ∈ w, e ∈ bonds dim L
  · have hv : ∀ e ∈ w.map (bondMap p).symm, e ∈ bonds dim L := by
      intro e he
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
      rw [← h.mem_bonds,Equiv.apply_symm_apply]
      exact hw d hd
    simp_rw [remap_fiber]
    rw [← ofReal_measureReal (μ := law dim s) (s := {ω | ordered (bonds dim L) n ω = w.map (bondMap p).symm}),
        ← ofReal_measureReal (μ := law dim s) (s := {ω | ordered (bonds dim L) n ω = w}),
        ordered_law _ _ _ _ hv,ordered_law _ _ _ _ hw,List.length_map]
  have hu : {ω | ordered (bonds dim L) n ω = w} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω e => hw ?_
    rw [← show ordered (bonds dim L) n ω = w from e]
    exact ordered_support _ _ _
  have hv : {ω | (ordered (bonds dim L) n ω).map (bondMap p) = w} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω e => hw ?_
    rw [← show (ordered (bonds dim L) n ω).map (bondMap p) = w from e]
    intro d hd
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
    exact (h.mem_bonds b).mpr (ordered_support _ _ _ _ hb)
  rw [hu,hv]

theorem word_event (W : (Sample dim) → List (Edge dim)) (P : List (Edge dim) → Prop) :
    {ω | P (W ω)} = ⋃ w : {w // P w}, {ω | W ω = w.val} := by
  ext ω
  simp

theorem word_probability (s : ℝ) (W : (Sample dim) → List (Edge dim))
    (h : ∀ w, MeasurableSet {ω | W ω = w}) (P : List (Edge dim) → Prop) :
    law dim s {ω | P (W ω)} = ∑' w : {w // P w}, law dim s {ω | W ω = w.val} := by
  rw [word_event W P]
  refine measure_iUnion ?_ (fun _ => h _)
  intro i j hij
  exact Set.disjoint_left.mpr fun _ a b => hij (Subtype.ext (a.symm.trans b))

theorem Translation.invariant (h : Translation L p) (s : ℝ) (n : ℕ) (P : List (Edge dim) → Prop) :
    law dim s {ω | P ((ordered (bonds dim L) n ω).map (bondMap p))} =
    law dim s {ω | P (ordered (bonds dim L) n ω)} := by
  have hm (v : List (Edge dim)) :
      MeasurableSet {ω | (ordered (bonds dim L) n ω).map (bondMap p) = v} := by
    simp_rw [remap_fiber]
    exact measurable_ordered ..
  rw [word_probability s _ hm P,word_probability s _ (measurable_ordered (bonds dim L) n) P]
  exact tsum_congr fun w => h.fiber s n w.val

/-- Each vertex has the same return tail as the origin, including at time zero. -/
theorem vertex_tail (s : ℝ) (hx : x ∈ sites dim L) (k : ℕ) :
    (law dim s).real {ω | Long (box s L ω) x k} = torusTail dim s k L := by
  obtain ⟨p,rfl,h⟩ := move_origin hx
  let P (w : List (Edge dim)) := Long (transact (endpoint L) w) (p 0) k
  have act (ω : (Sample dim)) :
      box s L ω = transact (endpoint L) (ordered (bonds dim L) (pieces s) ω) :=
    funext (torus_action s L ω)
  unfold torusTail Measure.real
  simp_rw [act]
  apply congrArg ENNReal.toReal
  refine (h.invariant s (pieces s) P).symm.trans ?_
  apply congrArg (law dim s)
  ext ω
  exact h.long_iff (ordered_support _ _ ω) 0 k

/-- Arbitrary properties determined by the finite permutation are measurable. -/
theorem measurable_event (s : ℝ) (L : ℕ) (P : ((Site dim) → (Site dim)) → Prop) :
    MeasurableSet {ω | P (box s L ω)} := by
  have act (ω : (Sample dim)) :
      box s L ω = transact (endpoint L) (ordered (bonds dim L) (pieces s) ω) :=
    funext (torus_action s L ω)
  simp_rw [act]
  rw [word_event _ (fun w => P (transact (endpoint L) w))]
  exact MeasurableSet.iUnion fun _ => measurable_ordered ..

theorem mass_expectation (s : ℝ) (L k : ℕ) :
    Integrable (fun ω => longFraction L (box s L ω) k) (law dim s) ∧
    (∫ ω, longFraction L (box s L ω) k ∂law dim s) = torusTail dim s k L := by
  let g (x : (Site dim)) := {ω | Long (box s L ω) x k}.indicator (1 : (Sample dim) → ℝ)
  have hg (x : (Site dim)) (_ : x ∈ sites dim L) : Integrable (g x) (law dim s) :=
    (integrable_const (1 : ℝ)).indicator (measurable_long (measurable_box s L) x k)
  have repr (ω : (Sample dim)) :
      longFraction L (box s L ω) k = (∑ x ∈ sites dim L, g x ω) / (sites dim L).card := by
    simp only [longFraction,g,Set.indicator_apply,Pi.one_apply,Set.mem_ofPred_eq,Finset.sum_boole]
  simp_rw [repr]
  refine ⟨(integrable_finsetSum _ hg).div_const _,?_⟩
  have val (x : (Site dim)) (hx : x ∈ sites dim L) : (∫ ω, g x ω ∂law dim s) = torusTail dim s k L :=
    (integral_indicator_one (measurable_long (measurable_box s L) x k)).trans (vertex_tail s hx k)
  rw [integral_div,integral_finsetSum _ hg,Finset.sum_congr rfl val,Finset.sum_const,nsmul_eq_mul,
      mul_div_cancel_left₀ _ (by exact_mod_cast (sites_card_pos dim L).ne')]

end Toth34.Torus

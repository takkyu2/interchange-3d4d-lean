module

/- Adapted from Toth/Labels.lean in square-interchange-lean (Apache-2.0). -/

public import Toth34.Ranks
public import Toth34.ClockMesh

/-! Counting all labelings of an edge word by the available distinct clock rings. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth34

variable {dim : ℕ}

namespace Slots

def labellings (S : Finset (Tick dim)) (l : List (Edge dim)) :=
  S.toList.permutations.toFinset.filter fun w => w.map Prod.fst = l

theorem labellings_iff {S : Finset (Tick dim)} {l : List (Edge dim)} {a : List (Tick dim)} :
    a ∈ labellings S l ↔ a.Nodup ∧ a.toFinset = S ∧ a.map Prod.fst = l := by
  simp only [labellings,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨S.nodup_toList.perm p.symm,by ext x; simp [p.mem_iff],h⟩
  rintro ⟨nd,rfl,h⟩
  exact ⟨(List.perm_ext_iff_of_nodup nd (Finset.nodup_toList _)).mpr (by simp),h⟩

def over (S : Finset (Tick dim)) (e : (Edge dim)) := S.filter fun t => t.1 = e

theorem label_step (S : Finset (Tick dim)) (e : (Edge dim)) (l : List (Edge dim)) :
    (labellings S (e::l)).card = ∑ t ∈ over S e, (labellings (S.erase t) l).card := by
  rw [← Finset.card_sigma,eq_comm]
  apply Finset.card_bij fun (a : Σ _ : (Tick dim), List (Tick dim)) _ => a.1::a.2
  · rintro ⟨x,w⟩ h
    obtain ⟨hx,hw⟩ := Finset.mem_sigma.mp h
    obtain ⟨hxS,rfl⟩ := Finset.mem_filter.mp hx
    obtain ⟨nd,d,k⟩ := labellings_iff.mp hw
    apply labellings_iff.mpr
    simp [List.nodup_cons,nd,d,k,Finset.insert_erase hxS,show x ∉ w by
      rw [← List.mem_toFinset,d]; simp]
  · rintro ⟨x,v⟩ _ ⟨y,w⟩ _ h
    simp only [List.cons.injEq] at h
    rw [h.1,h.2]
  rintro (_|⟨x,w⟩) h
  · simp [labellings_iff] at h
  rw [labellings_iff,List.nodup_cons,List.toFinset_cons,List.map_cons,List.cons.injEq] at h
  obtain ⟨⟨hx,nd⟩,rfl,rfl,k⟩ := h
  exact ⟨⟨x,w⟩,Finset.mem_sigma.mpr ⟨by simp [over],
    labellings_iff.mpr ⟨nd,(Finset.erase_insert (by simpa)).symm,k⟩⟩,rfl⟩

theorem label_count (F : Finset (Edge dim)) (l : List (Edge dim)) (S : Finset (Tick dim))
    (hl : ∀ e ∈ l, e ∈ F) (hs : ∀ e, (over S e).card = l.count e) :
    (labellings S l).card = ∏ e ∈ F, (l.count e).factorial := by
  induction l generalizing S with
  | nil =>
    have eq : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro t ht
      have h : (over S t.1).card = 0 := by simpa using hs t.1
      exact ((Finset.card_pos (s := over S t.1)).mpr ⟨t,Finset.mem_filter.mpr ⟨ht,rfl⟩⟩).ne' h
    rw [eq]
    have em : labellings (dim := dim) ∅ [] = {[]} := by ext w; cases w <;> simp [labellings_iff]
    simp [em]
  | cons e l ih =>
    rw [label_step]
    have hstep (t : (Tick dim)) (ht : t ∈ over S e) :
        (labellings (S.erase t) l).card = ∏ d ∈ F, (l.count d).factorial := by
      apply ih _ (fun d hd => hl d (List.mem_cons_of_mem _ hd))
      intro d
      rw [over,Finset.filter_erase]
      change ((over S d).erase t).card = _
      by_cases he : e = d
      · subst d
        rw [Finset.card_erase_of_mem ht]
        rw [hs,List.count_cons_self,Nat.add_sub_cancel]
      have ne : t ∉ over S d := fun hd => he ((Finset.mem_filter.mp ht).2.symm.trans
        (Finset.mem_filter.mp hd).2)
      rw [Finset.erase_eq_of_notMem ne,hs d,List.count_cons_of_ne he]
    have he := hl e (by simp)
    rw [Finset.sum_congr rfl hstep,Finset.sum_const,smul_eq_mul,hs e,List.count_cons_self,
      ← F.mul_prod_erase (fun d => (l.count d).factorial) he,
      ← F.mul_prod_erase (fun d => ((e::l).count d).factorial) he,
      List.count_cons_self,Nat.factorial_succ,mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun d hd =>
      by rw [List.count_cons_of_ne (Finset.ne_of_mem_erase hd).symm]


theorem count_fst (a : List (Tick dim)) (ha : a.Nodup) (e : (Edge dim)) :
    (over a.toFinset e).card = (a.map Prod.fst).count e := by
  induction a with
  | nil => simp [over]
  | cons t a ih =>
    obtain ⟨ht,nd⟩ := List.nodup_cons.mp ha
    have hn : t ∉ over a.toFinset e := fun h => ht (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
    rw [List.map_cons,List.count_cons,List.toFinset_cons,over,Finset.filter_insert]
    rw [← ih nd]
    by_cases he : t.1 = e
    · unfold over at hn ⊢
      rw [ite_eq_left he,Finset.card_insert_of_notMem hn]
      simp [he]
    rw [ite_eq_right he]
    simp [over,he]

def stock (l : List (Edge dim)) : Finset (Tick dim) :=
  l.toFinset.biUnion fun e => (Finset.range (l.count e)).image fun j => (e,j)

@[simp] theorem stock_iff {t : (Tick dim)} {l : List (Edge dim)} :
    t ∈ stock l ↔ t.2 < l.count t.1 := by
  obtain ⟨e,i⟩ := t
  simp [stock]
  exact fun h => List.count_pos_iff.mp (Nat.zero_le i |>.trans_lt h)

theorem stock_over (l : List (Edge dim)) (e : (Edge dim)) :
    (over (stock l) e).card = l.count e := by
  have eq : over (stock l) e = (Finset.range (l.count e)).image (fun i => (e,i)) := by
    ext ⟨d,j⟩
    simp [over,eq_comm,and_comm]
    grind
  rw [eq,Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),Finset.card_range]

theorem occurrence_iff (F : Finset (Edge dim)) (l : List (Edge dim)) (c : (Layer dim)) :
    (word F c).map Prod.fst = l ↔ word F c ∈ labellings (stock l) l := by
  rw [labellings_iff]
  refine ⟨fun h => ⟨nodup_word _ _,?_,h⟩,fun h => h.2.2⟩
  ext ⟨e,i⟩
  rw [stock_iff,← h,← count_fst _ (nodup_word _ _)]
  have eq : over (word F c).toFinset e =
      if e ∈ F then (Finset.range (c e).1).image (fun j => (e,j)) else ∅ := by
    ext ⟨d,j⟩
    by_cases hd : d = e
    · subst d; by_cases he : e ∈ F <;> simp [over,he]
    by_cases he : e ∈ F <;> simp [over,hd,he,Ne.symm hd]
  rw [eq]
  by_cases he : e ∈ F
  · rw [ite_eq_left he,Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_range]
    simp [he]
  simp [he]

theorem total_count (F : Finset (Edge dim)) (l : List (Edge dim)) (hl : ∀ e ∈ l, e ∈ F) :
    ∑ e ∈ F, l.count e = l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.count_cons,beq_iff_eq,Finset.sum_add_distrib,
      ih (fun d hd => hl _ (List.mem_cons_of_mem _ hd)),Finset.sum_ite_eq,ite_eq_left (hl e (by simp)),
      List.length_cons]


def edgeWord (F : Finset (Edge dim)) (c : (Layer dim)) := (word F c).map Prod.fst

theorem measurable_edgeWord_eq (F : Finset (Edge dim)) (l : List (Edge dim)) :
    Measurable fun c => edgeWord F c = l := by
  have eq (c : (Layer dim)) : edgeWord F c = l ↔ ∃ w, word F c = w ∧ w.map Prod.fst = l := by
    simp [edgeWord]
  simp_rw [eq]
  exact Measurable.exists fun w => (measurable_word_eq F w).and measurable_const

def weight (r : ℝ) (m k : ℕ) : ℝ := (Real.exp (-r)) ^ m * r ^ k / k.factorial

theorem edgeWord_prob (s : ℝ) (F : Finset (Edge dim)) (l : List (Edge dim)) (hl : ∀ e ∈ l, e ∈ F) :
    (layerLaw dim s).real {c | edgeWord F c = l} = weight (rate s) F.card l.length := by
  let A := labellings (stock l) l
  let E := fun w : List (Tick dim) => {c | word F c = w}
  have eq : {c | edgeWord F c = l} = ⋃ a ∈ A, E a := by
    ext c
    simp only [edgeWord,mem_ofPred_eq,occurrence_iff,mem_iUnion,E]
    simp [A]
  have H : (A : Set (List (Tick dim))).PairwiseDisjoint E :=
    pairwiseDisjoint_fiber (word F) _
  have ha (w : List (Tick dim)) (hw : w ∈ A) :
      (layerLaw dim s).real (E w) =
      (∏ e ∈ F, (poissonMeasure (rate s)).real {l.count e}) / l.length.factorial := by
    obtain ⟨hn,hw',he⟩ := labellings_iff.mp hw
    have h : spells F (fun e => l.count e) w := by
      refine ⟨hn,fun t => ?_⟩
      rw [← List.mem_toFinset,hw',stock_iff]
      exact ⟨fun ht => ⟨hl _ (List.count_pos_iff.mp ((Nat.zero_le _).trans_lt ht)),ht⟩,And.right⟩
    unfold E
    rw [word_prob s F _ h,show w.length = l.length by
      rw [← he,List.length_map]]
  rw [eq,measureReal_biUnion_finset H (fun w _ => (measurable_word_eq F w).setOf),
    Finset.sum_congr rfl ha,Finset.sum_const,nsmul_eq_mul,
    show A.card = _ from label_count F l (stock l) hl (stock_over l)]
  simp_rw [poissonMeasure_real_singleton]
  rw [Nat.cast_prod,← mul_div_assoc,← Finset.prod_mul_distrib]
  have hc (e : (Edge dim)) (_ : e ∈ F) :
      ((l.count e).factorial : ℝ) * (Real.exp (-(rate s:ℝ)) * (rate s:ℝ) ^ l.count e /
      (l.count e).factorial) = Real.exp (-(rate s:ℝ)) * (rate s:ℝ) ^ l.count e :=
    mul_div_cancel₀ _ (by positivity)
  rw [Finset.prod_congr rfl hc,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.prod_pow_eq_pow_sum,total_count F l hl]
  rfl


theorem record_prob (s : ℝ) (F : Finset (Edge dim)) (w : Words dim s) (h : ∀ i, ∀ e ∈ w i, e ∈ F) :
    (law dim s).real {ω | record s F ω = w} =
      ∏ i, weight (rate s) F.card (w i).length := by
  let E (i : ↥(Finset.range (pieces s))) := {c | edgeWord F c = w i}
  have he (i) : MeasurableSet (E i) := (measurable_edgeWord_eq _ _).setOf
  have eq : {ω | record s F ω = w} =
      {ω : (Sample dim) | ∀ i : ↥(Finset.range (pieces s)), ω i ∈ E i} := by
    ext ω
    exact ⟨fun h i => congrFun h i,fun h => funext h⟩
  rw [eq,law,finite_eval _ _ E he]
  exact Finset.prod_congr rfl fun i _ => edgeWord_prob s F (w i) (h i)

theorem weight_nonneg {r : ℝ} (hr : 0 ≤ r) (m k : ℕ) : 0 ≤ weight r m k := by
  unfold weight
  positivity

theorem weight_step {r : ℝ} (hr : 0 < r) (m k : ℕ) :
    weight r m k = ((k:ℝ)+1) / r * weight r m (k+1) := by
  simp only [weight,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

theorem weight_insert {r : ℝ} (hr : 0 < r) (m k l N : ℕ) (hn : k+l ≤ N) :
    weight r m k ≤ ((N:ℝ) / r)^l * weight r m (k+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    apply (ih (by omega)).trans
    rw [pow_succ,mul_assoc,← Nat.add_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [weight_step hr m (k+l)]
    apply mul_le_mul_of_nonneg_right _ (weight_nonneg hr.le _ _)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hn) hr.le

end Slots
end Toth34

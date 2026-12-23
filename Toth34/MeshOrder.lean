module

public import Toth34.EqualBins
public import Toth34.CycleWord

/-! List all switches, including silent ones, in phase, bin and lexicographic edge order. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Slots

set_option synthInstance.maxSize 512
variable {d : ℕ}

abbrev LayerIndex (s : ℝ) := ↥(range (pieces s))
abbrev Inputs (s : ℝ) (F : Finset (Edge d)) (n : ℕ) := Gate s F (Fin (n+1))

def layers (s : ℝ) : List (LayerIndex s) := univ.sort (· ≤ ·)
def bins (n : ℕ) : List (Fin (n+1)) := univ.sort (· ≤ ·)

def tag (e : Edge d) : Lex (Site d) ×ₗ Fin d := toLex (toLex e.1,e.2)

@[instance_reducible] def dict (F : Finset (Edge d)) : LinearOrder ↥F :=
  LinearOrder.lift' (fun e => tag e.val) (by
    intro a b h
    exact Subtype.ext (congrArg (fun z => (ofLex (ofLex z).1,(ofLex z).2)) h))

def increasing (A : Type) [Fintype A] [LinearOrder A] : List A := univ.sort (· ≤ ·)

theorem increasing_mem (A : Type) [Fintype A] [LinearOrder A] (x : A) :
    x ∈ increasing A := by simp [increasing]
theorem increasing_length (A : Type) [Fintype A] [LinearOrder A] :
    (increasing A).length = Fintype.card A := by simp [increasing]
theorem increasing_nd (A : Type) [Fintype A] [LinearOrder A] :
    (increasing A).Nodup := sort_nodup _ _
theorem increasing_le (A : Type) [Fintype A] [LinearOrder A] :
    (increasing A).Pairwise (· ≤ ·) := pairwise_sort _ _

def sweep (F : Finset (Edge d)) : List ↥F := @increasing _ _ (dict F)

def line (F : Finset (Edge d)) (n : ℕ) : List (↥F × Fin (n+1)) :=
  ((bins n) ×ˢ (sweep F)).map Prod.swap

def serial (s : ℝ) (F : Finset (Edge d)) (n : ℕ) : List (Inputs s F n) :=
  layers s ×ˢ line F n

@[simp] theorem layers_mem (s : ℝ) (i : LayerIndex s) : i ∈ layers s := by simp [layers]

@[simp] theorem sweep_mem (F : Finset (Edge d)) (i : F) : i ∈ sweep F := @increasing_mem _ _ (dict F) i

@[simp] theorem sweep_length (F : Finset (Edge d)) : (sweep F).length = F.card := by
  rw [sweep,@increasing_length _ _ (dict F),Fintype.card_coe]

theorem sweep_nd (F : Finset (Edge d)) : (sweep F).Nodup := by
  exact @increasing_nd _ _ (dict F)

@[simp] theorem line_mem (F : Finset (Edge d)) (n : ℕ) (i : ↥F × Fin (n+1)) :
    i ∈ line F n := by
  obtain ⟨x,k⟩ := i
  exact List.mem_map.mpr ⟨(k,x),List.mem_product.mpr ⟨by simp [bins],sweep_mem _ _⟩,rfl⟩

theorem line_nd (F : Finset (Edge d)) (n : ℕ) : (line F n).Nodup :=
  List.Nodup.map Prod.swap_injective (List.Nodup.product (sort_nodup _ _) (sweep_nd F))

theorem serial_mem (s : ℝ) (F : Finset (Edge d)) (n : ℕ) (i : Inputs s F n) :
    i ∈ serial s F n := List.mem_product.mpr ⟨layers_mem _ _,line_mem _ _ _⟩

theorem serial_nd (s : ℝ) (F : Finset (Edge d)) (n : ℕ) : (serial s F n).Nodup :=
  List.Nodup.product (sort_nodup _ _) (line_nd _ _)

theorem layers_order (s : ℝ) : (layers s).map Subtype.val = List.range (pieces s) := by
  have eq : univ.map (Function.Embedding.subtype
      (fun i => i ∈ range (pieces s))) = range (pieces s) := by ext; simp
  have e := Finset.map_sort (Function.Embedding.subtype (fun i => i ∈ range (pieces s)))
    univ (· ≤ ·) (· ≤ ·) (by intros; rfl)
  rw [eq,sort_range] at e
  exact e

theorem monotone_line (F : Finset (Edge d)) (n : ℕ) : (line F n).Pairwise
    (fun a b => encode a.1.val a.2 ≤ encode b.1.val b.2) := by
  rw [line,List.pairwise_map]
  change ((bins n).flatMap fun i => (sweep F).map (Prod.mk i)).Pairwise _
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    rw [List.pairwise_map]
    have h := @increasing_le _ _ (dict F)
    change (sweep F).Pairwise (fun a b => encode a.val i ≤ encode b.val i)
    apply h.imp
    intro a b ha
    rw [Prod.Lex.le_iff]
    exact .inr ⟨rfl,ha⟩
  have h : (bins n).Pairwise (· < ·) :=
    ((pairwise_sort _ _).and (List.nodup_iff_pairwise_ne.mp (sort_nodup _ _))).imp
      fun {_ _} h => lt_of_le_of_ne h.1 h.2
  apply h.imp
  intro i j he x hx y hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
  exact Prod.Lex.le_iff.mpr (.inl he)

theorem layer_read (s : ℝ) (F : Finset (Edge d)) (n : ℕ) (w : Inputs s F n → Bool)
    (i : LayerIndex s) : approx s F n w i =
      ((line F n).filter fun x => w (i,x)).map (fun x => x.1.val) := by
  let A := (line F n).filter fun x => w (i,x)
  let enc (x : ↥F × Fin (n+1)) := encode x.1.val x.2
  have hin : Injective enc := by
    rintro ⟨x,t⟩ ⟨y,u⟩ h
    exact Prod.ext (Subtype.ext (congrArg decode h)) (congrArg (fun c => (ofLex c).1) h)
  have e : meshSet s F n w i = (A.map enc).toFinset := by
    ext a
    simp [meshSet,A,enc]
  have h : A.Nodup := (line_nd F n).filter _
  have eq : (A.map enc).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr ((monotone_line F n).filter _)
  rw [approx,e,(List.toFinset_sort _ (h.map hin)).mpr eq,List.map_map]
  rfl

variable {Y : Type}

theorem repeat_const {A B : Type} (l : List A) (v : List B) :
    (l.flatMap fun _ => v) = copies l.length v := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.length_cons,copies.succ,List.flatMap_cons,ih]

theorem nested (a b : ℕ) (v : List Y) : copies a (copies b v) = copies (a*b) v := by
  induction a with
  | zero => simp
  | succ a ih => rw [copies.succ,ih,Nat.succ_mul,add_comm,copies.add]

theorem product_as {A B : Type} (l : List A) (v : List B) :
    l ×ˢ v = l.flatMap (fun i => v.map (Prod.mk i)) := rfl

theorem const_order (s : ℝ) (F : Finset (Edge d)) (n : ℕ) (g : ↥F → Y) :
    (serial s F n).map (fun i => g i.2.1) = copies (slots s n) ((sweep F).map g) := by
  simp only [serial,line,product_as,List.map_flatMap,List.map_map,Function.comp_def,
    Prod.swap,repeat_const,nested]
  simp [bins,layers,slots]

def concatenate (s : ℝ) (w : Words d s) : List (Edge d) := (layers s).flatMap w

theorem serial_read (s : ℝ) (F : Finset (Edge d)) (n : ℕ) (w : Inputs s F n → Bool) :
    concatenate s (approx s F n w) =
      ((serial s F n).filter w).map (fun i => i.2.1.val) := by
  have e : approx s F n w = fun i =>
      ((line F n).filter fun x => w (i,x)).map (fun x => x.1.val) :=
    funext (layer_read s F n w)
  simp only [concatenate,e,serial,product_as,List.filter_flatMap,List.map_flatMap,
    List.filter_map,List.map_map,Function.comp_def]

end Toth34.Slots

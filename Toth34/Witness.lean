module

public import Toth34.Chart

/-! Witnesses for poorly connected blocks. Every branching has separated children. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Grid

variable {d N : ℕ} {X : Type} [DecidableEq X] [Fintype X] {G : Ground X} {B : ℕ}

def Sparse (G : Ground X) (B b : ℕ) (T : Finset X) :=
  ∀ (x : X) (j : ℕ), (T ∩ ball G x (B^j)).card ≤ 6*b^j

theorem sparse_small {b : ℕ} (hb : 0 < b) {T : Finset X} (ht : T.card ≤ 6) :
    Sparse G B b T := by
  intro x j
  exact (card_le_card inter_subset_left).trans
    (ht.trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem Sparse.widen {b c : ℕ} {T : Finset X} (h : Sparse G B b T) (e : b ≤ c) :
    Sparse G B c T := fun x j => (h x j).trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left e j))

def region (B : ℕ) (u : Coord d) := cube (dil B u) (8*B)

def forks (B : ℕ) (u : Coord d) :=
  (region B u ×ˢ region B u).filter fun a => ¬Close 256 a.1 a.2

def branching (B : ℕ) : ℕ := (33^4)^6 + ((16*B+1)^4)^2

theorem fork_count (hd : d ≤ 4) (u : Coord d) : (forks B u).card ≤ branching B := by
  have h : (region B u).card ≤ (16*B+1)^4 := by
    rw [region,cube_card,show 2*(8*B)=16*B by omega]
    exact Nat.pow_le_pow_right (by omega) hd
  refine (card_filter_le _ _).trans ?_
  rw [card_product]
  exact (Nat.mul_le_mul h h).trans (by rw [← pow_two]; exact Nat.le_add_left _ _)

namespace Chart

variable (C : Chart d N G)

def witnesses (B : ℕ) : ℕ → Coord d → Finset (Finset X)
  | 0, u => powersetCard 6 ((cube u 16).image C.proj)
  | j+1, u => (forks B u).biUnion fun v =>
    (witnesses B j v.1 ×ˢ witnesses B j v.2).image (fun T => T.1 ∪ T.2)

def Clear (B : ℕ) (O : Finset X) (j : ℕ) (u : Coord d) :=
  ∀ T ∈ C.witnesses B j u, ¬T ⊆ O

variable {C} {O : Finset X} {j : ℕ} {u v w : Coord d}

theorem Clear.base (h : C.Clear B O 0 u) :
    (((cube u 16).image C.proj) ∩ O).card < 6 := by
  by_contra! e
  obtain ⟨t,ht,eq⟩ := exists_subset_card_eq e
  exact h t (mem_powersetCard.mpr ⟨ht.trans inter_subset_left,eq⟩)
    (ht.trans inter_subset_right)

theorem Clear.cluster (h : C.Clear B O (j+1) u) (a : v ∈ region B u)
    (b : w ∈ region B u) (p : ¬C.Clear B O j v) (q : ¬C.Clear B O j w) : Close 256 v w := by
  unfold Clear at p q
  push Not at p q
  obtain ⟨V,hv,e⟩ := p
  obtain ⟨W,hw,f⟩ := q
  by_contra hn
  apply h (V ∪ W) _ (union_subset e f)
  rw [witnesses]
  exact mem_biUnion.mpr ⟨(v,w),mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,hn⟩,
    mem_image.mpr ⟨(V,W),mem_product.mpr ⟨hv,hw⟩,rfl⟩⟩

variable (C) (B)

theorem count (hd : d ≤ 4) (j : ℕ) (u : Coord d) :
    branching B * (C.witnesses B j u).card ≤ (branching B ^ 2) ^ (2^j) := by
  induction j generalizing u with
  | zero =>
    rw [witnesses,card_powersetCard,pow_zero,pow_one,pow_two]
    have b : ((cube u 16).image C.proj).card ≤ 33^4 := by
      refine card_image_le.trans ?_
      rw [cube_card]
      exact Nat.pow_le_pow_right (by decide : 33 > 0) hd
    exact Nat.mul_le_mul_left _ ((Nat.choose_le_pow _ _).trans
      ((Nat.pow_le_pow_left b _).trans (Nat.le_add_right _ _)))
  | succ j ih =>
    let f (v : Coord d × Coord d) :=
      (C.witnesses B j v.1 ×ˢ C.witnesses B j v.2).image (fun T => T.1 ∪ T.2)
    let K := (branching B ^ 2) ^ (2^j)
    let M := branching B
    have hm : 0 < M := by unfold M branching; positivity
    have each (v : Coord d × Coord d) : (f v).card ≤ (K/M)*(K/M) := by
      have g (v : Coord d) : (C.witnesses B j v).card ≤ K/M :=
        (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; exact ih v)
      exact card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul (g _) (g _))
    rw [witnesses,pow_succ 2 j,pow_mul,pow_two]
    have e := card_biUnion_le_card_mul (forks B u) f _ (fun v _ => each v)
    refine (Nat.mul_le_mul_left M (e.trans (Nat.mul_le_mul_right _ (fork_count hd u)))).trans ?_
    change M * (M * (K/M * (K/M))) ≤ K*K
    rw [show M * (M * (K/M * (K/M))) = (K/M*M) * (K/M*M) by ring]
    exact Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

theorem count_le (hd : d ≤ 4) (j : ℕ) (u : Coord d) :
    (C.witnesses B j u).card ≤ (branching B ^ 2) ^ (2^j) :=
  (Nat.le_mul_of_pos_left _ (show 0 < branching B by unfold branching; positivity)).trans
    (C.count B hd j u)

end Chart
end Toth34.Grid

module

public import Toth34.Observe

/-! Attach a two-way switch with an external pin before every original wire. -/

@[expose] public section
noncomputable section

open Classical Finset Function
namespace Toth34.Ports

open Sum Readers Route

abbrev Wire (S : Type*) := S ⊕ S ⊕ S

variable {S G : Type*}
def core (x : S) : Wire S := inl x
def mid (x : S) : Wire S := inr (inl x)
def port (x : S) : Wire S := inr (inr x)

def connect (π : Equiv.Perm S) (r : S → Bool) : Equiv.Perm (Wire S) where
  toFun
    | inl x => mid (π x)
    | inr (inl x) => if r x then port x else core x
    | inr (inr x) => if r x then core x else port x
  invFun
    | inl x => if r x then port x else mid x
    | inr (inl x) => core (π.symm x)
    | inr (inr x) => if r x then mid x else port x
  left_inv := by
    rintro (x|x|x) <;> cases h : r x <;> simp [core,mid,port,h]
  right_inv := by
    rintro (x|x|x) <;> cases h : r x <;> simp [core,mid,port,h]

def base (w : G ⊕ S → Bool) (k : G) := w (inl k)
def aux (w : G ⊕ S → Bool) (z : S) := w (inr z)

variable [DecidableEq S] [DecidableEq G] (c : Wiring S G)

def query : Wire S → Option (G ⊕ S)
  | inl x => (c.query x).map inl
  | inr (inl x) => some (inr x)
  | inr (inr x) => some (inr x)

theorem base_left (w : G ⊕ S → Bool) (k : G) (t : Bool) :
    base (update w (inl k) t) = update (base w) k t := by
  funext i
  by_cases h : i = k
  · simp [h,base]
  simp [base,h]

def attach : Wiring (Wire S) (G ⊕ S) where
  perm w := connect (c.perm (base w)) (aux w)
  query := query c
  local_change := by
    rintro w (k|k) t (x|x|x) h
    · change mid (c.perm _ _) = mid (c.perm _ _)
      rw [base_left,c.local_change]
      intro hm
      simp [query,hm] at h
    · simp [connect,aux]
      rfl
    · simp [connect,aux]
      rfl
    · have eq : base (update w (inr k) t) = base w := by ext; simp [base]
      rw [eq]
      rfl
    · simp [query] at h
      simp [connect,aux,h]
      rfl
    · simp [query] at h
      simp [connect,aux,h]
      rfl
  capacity := by
    rintro (k|k) (x|x|x) (y|y|y) (z|z|z) hx hy hz h <;>
      simp [query] at hx hy hz h ⊢ <;> try (subst_vars; simp_all)
    exact c.capacity k x y z hx hy hz h

variable [Fintype S]

def cuts (P : Finset S) : Finset (Wire S) := P.image core ∪ univ.image port
def selected (r : S → Bool) : Finset S := univ.filter (fun x => r x = true)

omit [DecidableEq S] in
@[simp] theorem selected_iff (r : S → Bool) (x : S) : x ∈ selected r ↔ r x = true := by
  simp [selected]

@[simp] theorem core_cut (P : Finset S) (x : S) : core x ∈ cuts P ↔ x ∈ P := by
  simp [cuts,core,port]

@[simp] theorem mid_cut (P : Finset S) (x : S) : mid x ∉ cuts P := by
  simp [cuts,mid,core,port]

@[simp] theorem port_cut (P : Finset S) (x : S) : port x ∈ cuts P := by
  simp [cuts,core,port]

omit [DecidableEq S] [Fintype S] in
@[simp] theorem core_step (π : Equiv.Perm S) (r : S → Bool) (x : S) :
    connect π r (core x) = mid (π x) := rfl
omit [DecidableEq S] [Fintype S] in
@[simp] theorem mid_step (π : Equiv.Perm S) (r : S → Bool) (x : S) :
    connect π r (mid x) = if r x then port x else core x := rfl

theorem exit_eq (π : Equiv.Perm S) (P : Finset S) (r : S → Bool) (x : S)
    (h : Live π (P ∪ selected r) x) :
    Route.exit (connect π r) (cuts P) (core x) =
      (Route.exit π (P ∪ selected r) x).map (fun z => if r z then port z else core z) := by
  rw [exit_forward (π := connect π r) (x := core x) (by simp), core_step]
  by_cases hp : π x ∈ P ∪ selected r
  · have he : connect π r (mid (π x)) ∈ cuts P := by
      cases e : r (π x) <;> simp [e] at hp ⊢
      exact hp
    rw [exit_pin he,mid_step,exit_pin hp]
    rfl
  have ht : r (π x) = false := by simpa using (not_or.mp (mt mem_union.mpr hp)).2
  have hπ : π x ∉ P := fun h => hp (mem_union_left _ h)
  rw [exit_forward (π := connect π r) (x := mid (π x)) (by simp [ht,hπ]),
    mid_step,ht,ite_eq_right (by decide : ¬false = true),exit_forward hp]
  exact exit_eq π P r (π x) ((live_forward hp).mpr h)
termination_by lag π (P ∪ selected r) x
decreasing_by rw [lag_succ h hp]; omega

theorem hits_iff {P : Finset S} (B : Finset S) (w : G ⊕ S → Bool) {x : S} (hx : x ∈ P) :
    (attach c).hits (cuts P) (B.image core) w (core x) ↔
      c.hits (P ∪ selected (aux w)) (B \ selected (aux w)) (base w) x := by
  let π := c.perm (base w)
  have hl := pin_live π (mem_union_left (selected (aux w)) hx)
  obtain ⟨y,_,hy⟩ := exit_mem hl
  change Route.exit (connect π (aux w)) (cuts P) (core x) ∈ (B.image core).image some ↔
    Route.exit π (P ∪ selected (aux w)) x ∈ (B \ selected (aux w)).image some
  rw [exit_eq π P (aux w) x hl,hy]
  cases h : aux w y <;> simp [core,port,h]

variable [Fintype G]

theorem split_joint (p : G → Law Bool) (q : S → Law Bool) (f : (G → Bool) → (S → Bool) → ℝ) :
    (joint (Sum.elim p q)).E (fun w => f (base w) (aux w)) =
      (joint q).E fun r => (joint p).E fun w => f w r := by
  rw [Law.swap]
  let e := Equiv.sumArrowEquivProdArrow G S Bool
  let g (t : (G → Bool) × (S → Bool)) :=
    (joint p).mass t.1 * ((joint q).mass t.2 * f t.1 t.2)
  have h : (joint (Sum.elim p q)).E (fun w => f (base w) (aux w)) = ∑ t, g t := by
    apply Fintype.sum_equiv e
    intro w
    change (∏ i, (Sum.elim p q i).mass (w i)) * _ = _
    rw [Fintype.prod_sum_type,mul_assoc]
    rfl
  rw [h,Fintype.sum_prod_type]
  simp only [g,Law.E,mul_sum]

end Toth34.Ports

import Schrijver.ActiveNetwork

/-! # Subdividing the added pairs by vertices of degree two -/
noncomputable section
namespace Schrijver.Subdivision
open Real Finset Port Loop Network Sum
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
  {p : V × V → V × V}


abbrev Node (V : Type) := V ⊕ (V × V)
abbrev extSet (U : Finset V) (J : Finset (V × V)) : Finset (Node V) := (U.image inl) ∪ J.image inr

omit [Fintype V] in
@[simp] theorem ext_l : inl i ∈ extSet U J ↔ i ∈ U := by simp [extSet]

omit [Fintype V] in
@[simp] theorem ext_r : inr b ∈ extSet U J ↔ b ∈ J := by simp [extSet]

def edge (G : SimpleGraph V) (U : Finset V) (J : Finset (V × V)) (p : V × V → V × V) :
    Node V → Node V → Prop
  | inl i,inl j => i ∈ U ∧ j ∈ U ∧ G.Adj i j
  | inl i,inr b => b ∈ J ∧ b.1 = i
  | inr b,inl i => b ∈ J ∧ b.1 = i
  | inr a,inr b => a ∈ J ∧ p a = b

def graph (G : SimpleGraph V) (U : Finset V) (hp : Pairs J p) : SimpleGraph (Node V) where
  Adj := edge G U J p
  symm := by
    constructor
    rintro (i|a) (j|b) h
    · exact ⟨h.2.1,h.1,h.2.2.symm⟩
    · exact h
    · exact h
    · obtain ⟨ha,hb⟩ := h
      subst b
      exact ⟨hp.member ha,hp.inv a⟩
  loopless := by
    constructor
    rintro (i|b) h
    · exact h.2.2.ne rfl
    · exact (hp.move _).mpr h.1 h.2

variable (hp : Pairs J p)

omit [Fintype V] in
@[simp] theorem ll : (graph G U hp).Adj (inl i) (inl j) ↔ i ∈ U ∧ j ∈ U ∧ G.Adj i j := .rfl
omit [Fintype V] in
@[simp] theorem lr : (graph G U hp).Adj (inl i) (inr b) ↔ b ∈ J ∧ b.1 = i := .rfl
omit [Fintype V] in
@[simp] theorem rl : (graph G U hp).Adj (inr b) (inl i) ↔ b ∈ J ∧ b.1 = i := .rfl
omit [Fintype V] in
@[simp] theorem rr {a : V × V} : (graph G U hp).Adj (inr a) (inr b) ↔ a ∈ J ∧ p a = b := .rfl

theorem nbr_l (G : SimpleGraph V) (U : Finset V) (i : V) :
    nbr (graph G U hp) (inl i) = extSet (near G U i) (atRow Prod.fst J i) := by
  ext (j|a) <;> simp

theorem nbr_r (G : SimpleGraph V) (U : Finset V) (hb : b ∈ J) :
    nbr (graph G U hp) (inr b) = {inl b.1,inr (p b)} := by
  ext (i|a) <;> simp [hb,eq_comm]

theorem nbr_zero (G : SimpleGraph V) (U : Finset V) (hb : b ∉ J) :
    nbr (graph G U hp) (inr b) = ∅ := by
  ext (i|a) <;> simp [hb]

omit [Fintype V] in
theorem ext_size (U : Finset V) (J : Finset (V × V)) :
    (extSet U J).card = U.card + J.card := by
  rw [extSet,card_union_of_disjoint,card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective]
  exact disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨a,_,rfl⟩ := mem_image.mp h1
    simp at h2

theorem deg_l (G : SimpleGraph V) (U : Finset V) (i : V) :
    deg (graph G U hp) (inl i) = size G U i + occ Prod.fst J i := by
  rw [deg,nbr_l,ext_size]
  rfl

theorem deg_r (G : SimpleGraph V) (U : Finset V) (hb : b ∈ J) :
    deg (graph G U hp) (inr b) = 2 := by
  rw [deg,nbr_r hp G U hb,card_pair (by simp)]

theorem deg_zero (G : SimpleGraph V) (U : Finset V) (hb : b ∉ J) :
    deg (graph G U hp) (inr b) = 0 := by
  rw [deg,nbr_zero hp G U hb,card_empty]

end Schrijver.Subdivision

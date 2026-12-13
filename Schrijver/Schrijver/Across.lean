import Schrijver.Port

/-! # Pairings compatible with a prescribed orientation -/
noncomputable section
namespace Schrijver.Port
open Real Finset
open scoped Classical

variable {V : Type} {S A : Finset V} {p : V → V} {x : V}

structure Across (S A : Finset V) (p : V → V) : Prop extends Pairs S p where
  flip : ∀ x ∈ S, (p x ∈ A ↔ x ∉ A)

theorem Across.on_left (h : Across S A p) (ha : A ⊆ S) (hx : x ∈ A) : p x ∈ S \ A :=
  mem_sdiff.mpr ⟨h.member (ha hx),fun he => (h.flip x (ha hx)).mp he hx⟩

theorem Across.on_right (h : Across S A p) (hx : x ∈ S \ A) : p x ∈ A :=
  (h.flip x (mem_sdiff.mp hx).1).mpr (mem_sdiff.mp hx).2

def Across.toEquiv (h : Across S A p) (ha : A ⊆ S) : (↥A ≃ ↥(S \ A)) where
  toFun x := ⟨p x,h.on_left ha x.property⟩
  invFun y := ⟨p y,h.on_right y.property⟩
  left_inv _ := Subtype.ext (h.inv _)
  right_inv _ := Subtype.ext (h.inv _)

theorem Across.balance (h : Across S A p) (ha : A ⊆ S) : 2*A.card = S.card := by
  have he := Fintype.card_congr (h.toEquiv ha)
  rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset ha] at he
  have := card_le_card ha
  omega

def fromEquiv (e : ↥A ≃ ↥(S \ A)) (x : V) : V :=
  if h : x ∈ A then e ⟨x,h⟩ else if h : x ∈ S \ A then e.symm ⟨x,h⟩ else x

theorem left_rule (e : ↥A ≃ ↥(S \ A)) (hx : x ∈ A) :
    fromEquiv (S:=S) (A:=A) e x = (e ⟨x,hx⟩).val := by
  rw [fromEquiv,dif_pos hx]

theorem right_rule (e : ↥A ≃ ↥(S \ A)) (hx : x ∈ S \ A) :
    fromEquiv (S:=S) (A:=A) e x = (e.symm ⟨x,hx⟩).val := by
  rw [fromEquiv,dif_neg (mem_sdiff.mp hx).2,dif_pos hx]

theorem from_across (ha : A ⊆ S) (e : ↥A ≃ ↥(S \ A)) :
    Across S A (fromEquiv e) := by
  have ho (x : V) (hx : x ∉ S) : fromEquiv e x = x := by
    rw [fromEquiv,dif_neg (fun h => hx (ha h)),dif_neg (fun h => hx (mem_sdiff.mp h).1)]
  have hf (x : V) (hx : x ∈ S) : fromEquiv e x ∈ A ↔ x ∉ A := by
    by_cases h : x ∈ A
    · rw [left_rule e h]
      exact iff_of_false (mem_sdiff.mp (e ⟨x,h⟩).property).2 (not_not.mpr h)
    · have hh := mem_sdiff.mpr ⟨hx,h⟩
      rw [right_rule e hh]
      exact iff_of_true (e.symm ⟨x,hh⟩).property h
  refine ⟨⟨?_,?_⟩,hf⟩
  · intro x
    by_cases hx : x ∈ S
    · by_cases h : x ∈ A
      · rw [left_rule e h,right_rule e (e ⟨x,h⟩).property]
        simp
      · have hh := mem_sdiff.mpr ⟨hx,h⟩
        rw [right_rule e hh,left_rule e (e.symm ⟨x,hh⟩).property]
        simp
    · rw [ho x hx,ho x hx]
  · intro x
    constructor
    · intro hn
      by_contra hx
      exact hn (ho x hx)
    · intro hx h
      have h1 := hf x hx
      rw [h] at h1
      exact iff_not_self h1

end Schrijver.Port

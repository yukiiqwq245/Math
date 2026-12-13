import Mathlib.Data.Fintype.Perm
import Schrijver.Across

/-! # Counting compatible pairings by a bijection -/
noncomputable section
namespace Schrijver.Port
open Real Finset
open scoped Classical

variable {V : Type} [Fintype V] {S A : Finset V} {p : V → V}

def cross (S A : Finset V) := univ.filter (Across S A)

@[simp] theorem mem_cross : p ∈ cross S A ↔ Across S A p := by simp [cross]

def crossEquiv (ha : A ⊆ S) : ↥(cross S A) ≃ (↥A ≃ ↥(S \ A)) where
  toFun p := (mem_cross.mp p.property).toEquiv ha
  invFun e := ⟨fromEquiv e,mem_cross.mpr (from_across ha e)⟩
  left_inv p := by
    have h := mem_cross.mp p.property
    apply Subtype.ext
    funext i
    change fromEquiv (h.toEquiv ha) i = p.val i
    by_cases hi : i ∈ A
    · rw [left_rule _ hi]; rfl
    by_cases hs : i ∈ S
    · rw [right_rule _ (mem_sdiff.mpr ⟨hs,hi⟩)]; rfl
    rw [fromEquiv,dif_neg hi,dif_neg (fun h => hs (mem_sdiff.mp h).1),h.fixes hs]
  right_inv e := by
    ext x
    exact left_rule e x.property

theorem cross_card (ha : A ⊆ S) (hb : 2*A.card = S.card) :
    (cross S A).card = (S.card/2).factorial := by
  have h : Fintype.card ↥A = Fintype.card ↥(S \ A) := by
    rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset ha]
    omega
  obtain ⟨e⟩ := Fintype.card_eq.mp h
  have hh := Fintype.card_congr (crossEquiv ha)
  rw [Fintype.card_equiv e,Fintype.card_coe,Fintype.card_coe,show A.card=S.card/2 by omega] at hh
  exact hh

theorem cross_empty (ha : A ⊆ S) (hb : 2*A.card ≠ S.card) : cross S A = ∅ := by
  exact eq_empty_of_forall_notMem fun _ hp => hb ((mem_cross.mp hp).balance ha)

end Schrijver.Port

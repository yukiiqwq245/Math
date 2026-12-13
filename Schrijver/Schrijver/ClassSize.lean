import Schrijver.Character
import Schrijver.TwoColour
import Schrijver.Across

/-! # The number of unions of pairs -/
noncomputable section
namespace Schrijver.Port
open Real Finset
open scoped Classical

variable {V : Type} {S T A B Y : Finset V} {p q : V → V}

def saturate (S : Finset V) (p : V → V) (T : Finset V) :=
  S.filter fun i => i ∈ T ∨ p i ∈ T

@[simp] theorem mem_saturate {i : V} :
    i ∈ saturate S p T ↔ i ∈ S ∧ (i ∈ T ∨ p i ∈ T) := by simp [saturate]

theorem Pairs.saturate_mem (hp : Pairs S p) (T : Finset V) :
    saturate S p T ∈ classes S p := by
  refine mem_classes.mpr ⟨filter_subset _ _,fun i => ?_⟩
  simp only [mem_saturate,hp.stable i,hp.inv i,or_comm]

theorem Across.classes_card (ha : Across S A p) (hs : A ⊆ S) :
    (classes S p).card = 2^(S.card/2) := by
  have hh := ha.balance hs
  rw [show S.card / 2 = A.card by omega,← card_powerset A]
  refine card_bij' (fun T _ => A ∩ T) (fun T _ => saturate S p T)
    (fun T _ => mem_powerset.mpr inter_subset_left)
    (fun T _ => ha.toPairs.saturate_mem T) ?_ ?_
  · intro T ht
    obtain ⟨ht,hp⟩ := mem_classes.mp ht
    ext i
    rw [mem_saturate,mem_inter,mem_inter,hp i]
    by_cases hi : i ∈ S
    · rw [ha.flip i hi]; tauto
    · have hn : i ∉ T := fun h => hi (ht h)
      tauto
  · intro T ht
    have ht' := mem_powerset.mp ht
    ext i
    rw [mem_inter,mem_saturate]
    constructor
    · rintro ⟨hi,hi',hx|hx⟩
      · exact hx
      · exact ((ha.flip i hi').mp (ht' hx) hi).elim
    · intro h
      exact ⟨ht' h,hs (ht' h),Or.inl h⟩

theorem Pairs.class_size [Fintype V] (hp : Pairs S p) :
    (classes S p).card = 2^(S.card/2) := by
  obtain ⟨c,hc⟩ := two_colour hp hp
  have h : Across S (S.filter c) p := by
    refine ⟨hp,fun i hi => ?_⟩
    simp [hp.member hi,hi,(hc i hi).1]
  exact h.classes_card (filter_subset _ _)

end Schrijver.Port

import Schrijver.ActiveNetwork

/-! # Independent choices in two systems of pairs -/
noncomputable section
namespace Schrijver.Network
open Real Finset Port
open scoped Classical

variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
  {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}


theorem class_product (hd : Disjoint E J) (hp : Stable p E) (hj : Stable p J)
    (f : Finset A → ℝ) :
    (∑ Y ∈ classes (E ∪ J) p, f Y) =
      ∑ X ∈ classes E p, ∑ T ∈ classes J p, f (X ∪ T) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun x _ => x.1 ∪ x.2) (fun Y _ => (Y ∩ E,Y ∩ J)) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨ha,h1⟩ := mem_classes.mp ha
    obtain ⟨hb,h2⟩ := mem_classes.mp hb
    exact mem_classes.mpr ⟨union_subset_union ha hb,h1.union h2⟩
  · intro Y hy
    have h := (mem_classes.mp hy).2
    exact mem_product.mpr ⟨mem_classes.mpr ⟨inter_subset_right,h.inter hp⟩,
      mem_classes.mpr ⟨inter_subset_right,h.inter hj⟩⟩
  · rintro ⟨X,T⟩ h
    obtain ⟨hx,ht⟩ := mem_product.mp h
    have ha : X ⊆ E := (mem_classes.mp hx).1
    have hb : T ⊆ J := (mem_classes.mp ht).1
    apply Prod.ext <;> ext x <;> simp only [mem_inter,mem_union]
    · exact ⟨fun hh => hh.1.resolve_right (fun h1 => disjoint_left.mp hd hh.2 (hb h1)),
        fun hx => ⟨.inl hx,ha hx⟩⟩
    · exact ⟨fun hh => hh.1.resolve_left (fun h1 => disjoint_left.mp hd (ha h1) hh.2),
        fun ht => ⟨.inr ht,hb ht⟩⟩
  · intro Y hy
    ext x
    have hh : x ∈ Y → x ∈ E ∨ x ∈ J := fun h => mem_union.mp ((mem_classes.mp hy).1 h)
    simp only [mem_inter,mem_union]
    tauto

end Schrijver.Network

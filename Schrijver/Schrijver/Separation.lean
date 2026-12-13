import Schrijver.Transport
import Schrijver.Cyclic

/-! # Multiplication over a separation
No enumeration of components is needed. A two-way cut and induction on
the vertex count reduce the sharp theorem to the preconnected case.
-/
noncomputable section
open Finset
open scoped Classical
namespace Schrijver
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s : V → Prop}

abbrev part (G : SimpleGraph V) (s : V → Prop) : SimpleGraph {x // s x} :=
  G.induce {x | s x}

def ClosedPart (G : SimpleGraph V) (s : V → Prop) : Prop :=
  ∀ ⦃i j⦄, G.Adj i j → s i → s j

namespace ClosedPart
variable (h : ClosedPart G s)
omit [Fintype V] in
theorem comp (h : ClosedPart G s) : ClosedPart G (fun i => ¬s i) :=
  fun _ _ he hn ht => hn (h he.symm ht)

variable [DecidablePred s]

def inc (h : ClosedPart G s) : Inclusion (part G s) G :=
  ⟨Subtype.val, Subtype.val_injective, fun _ _ => Iff.rfl, fun i j e => ⟨⟨j,h e i.property⟩,rfl⟩⟩

theorem deg_part (h : ClosedPart G s) (i : {i // s i}) :
    deg (part G s) i = deg G i :=
  h.inc.deg_eq i

theorem even (h : ClosedPart G s) (hg : EvenDegrees G) : EvenDegrees (part G s) := by
  intro i; rw [h.deg_part]; exact hg _

theorem target_split (h : ClosedPart G s) :
    target G = target (part G s) * target (part G fun i => ¬s i) := by
  unfold target
  rw [← Fintype.prod_subtype_mul_prod_subtype s (fun v => factor (deg G v))]
  congr 1
  · apply prod_congr rfl; intro v _; rw [h.deg_part]
  · apply prod_congr rfl; intro v _
    exact congrArg factor (h.comp.deg_part v).symm

variable (a : EO (part G s)) (b : EO (part G fun i => ¬s i))

def rows (a : EO (part G s)) (b : EO (part G fun i => ¬s i)) (i : V) : Finset V :=
  if hi : s i then (a.val ⟨i,hi⟩).image Subtype.val
  else (b.val ⟨i,hi⟩).image Subtype.val

theorem row_left {i j : V} (hi : s i) (hj : s j) :
    j ∈ rows a b i ↔ (⟨j,hj⟩ : Subtype s) ∈ a.val ⟨i,hi⟩ := by
  rw [rows, dif_pos hi]
  rw [mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro z; exact ⟨⟨j,hj⟩,z,rfl⟩

theorem row_right {i j : V} (hi : ¬s i) (hj : ¬s j) :
    j ∈ rows a b i ↔ (⟨j,hj⟩ : {x // ¬ s x}) ∈ b.val ⟨i,hi⟩ := by
  rw [rows, dif_neg hi]
  rw [mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro z; exact ⟨⟨j,hj⟩,z,rfl⟩

theorem no_cross {i j : V} (hi : s i) (hj : ¬ s j) :
    j ∉ rows a b i ∧ i ∉ rows a b j := by
  rw [rows,rows,dif_pos hi,dif_neg hj]
  constructor
  · intro z; obtain ⟨w,_,rfl⟩ := mem_image.mp z; exact hj w.property
  · intro z; obtain ⟨w,_,rfl⟩ := mem_image.mp z; exact w.property hi

def join (h : ClosedPart G s) (a : EO (part G s)) (b : EO (part G fun i => ¬s i)) :
    EO G := by
  refine ⟨rows a b,⟨?_,?_⟩,?_⟩
  · intro i j
    by_cases hi : s i <;> by_cases hj : s j
    · rw [row_left a b hi hj, row_left a b hj hi]
      exact a.property.1.cover ⟨i,hi⟩ ⟨j,hj⟩
    · have hz := no_cross a b hi hj
      exact iff_of_false (fun e => hj (h e hi)) (fun e => e.elim hz.1 hz.2)
    · have hz := no_cross a b hj hi
      exact iff_of_false (fun e => hi (h e.symm hj)) (fun e => e.elim hz.2 hz.1)
    · rw [row_right a b hi hj, row_right a b hj hi]
      exact b.property.1.cover ⟨i,hi⟩ ⟨j,hj⟩
  · intro i j
    by_cases hi : s i <;> by_cases hj : s j
    · rw [row_left a b hi hj, row_left a b hj hi]
      exact a.property.1.disjoint _ _
    · exact fun z => ((no_cross a b hi hj).1 z).elim
    · exact fun z => ((no_cross a b hj hi).2 z).elim
    · rw [row_right a b hi hj, row_right a b hj hi]
      exact b.property.1.disjoint _ _
  · intro i
    by_cases hi : s i
    · rw [rows, dif_pos hi, card_image_of_injective _ Subtype.val_injective, a.property.2,
        h.deg_part]
    · rw [rows, dif_neg hi, card_image_of_injective _ Subtype.val_injective, b.property.2]
      exact h.comp.deg_part ⟨i,hi⟩

def split (h : ClosedPart G s) :
    EO G ≃ EO (part G s) × EO (part G fun i => ¬s i) where
  toFun p := (h.inc.restrict p, h.comp.inc.restrict p)
  invFun x := h.join x.1 x.2
  left_inv p := by
    apply Subtype.ext
    funext i
    change rows _ _ i = p.val i
    by_cases hi : s i
    · rw [rows,dif_pos hi]
      exact h.inc.image_pre ⟨i,hi⟩ _ (p.property.1.sub _)
    · rw [rows,dif_neg hi]
      exact h.comp.inc.image_pre ⟨i,hi⟩ _ (p.property.1.sub _)
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      ext j
      exact (h.inc.mem_restrict _ i j).trans (row_left _ _ i.property j.property)
    · apply Subtype.ext
      funext i
      ext j
      exact (h.comp.inc.mem_restrict _ i j).trans (row_right _ _ i.property j.property)

theorem epsilon_split (h : ClosedPart G s) :
    epsilon G = epsilon (part G s) * epsilon (part G fun i => ¬s i) := by
  simp only [epsilon_card, ← Fintype.card_prod]
  exact Fintype.card_congr h.split

end ClosedPart
end Schrijver

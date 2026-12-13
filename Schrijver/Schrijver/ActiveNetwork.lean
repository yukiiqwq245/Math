import Schrijver.FillCost
import Schrijver.Internal
import Schrijver.Expansion

/-! # Active simple graphs and their extra pairs -/
noncomputable section
namespace Schrijver.Network
open Real Finset Port
open scoped Classical

open Loop

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
  {p : V × V → V × V}


@[simp] theorem occ_bits (X : Row V) (i : V) :
    occ Prod.fst (bits X) i = (X i).card := by
  rw [occ,atRow,row_count,rows_bits]

theorem class_weight (G : SimpleGraph V) (X : Row V) :
    wt (deg G) (occ Prod.fst (bits X)) = weight G X := by
  simp [wt,weight]

theorem graph_mass (he : EvenDegrees G) (S : Finset V) :
    mass Prod.fst (deg G) (swapInside G S) (inside G S) = F G S := by
  rw [expansion he]
  symm
  refine sum_bij' (fun X _ => bits X) (fun T _ => rows T) ?_ ?_
    (fun X _ => rows_bits _) (fun T _ => bits_rows _)
    (fun X _ => (class_weight G X).symm)
  · intro X hx
    rwa [code_bits,← mem_codes]
  · intro T ht
    rwa [mem_codes,← code_bits,bits_rows]

theorem same_classes {A : Type} {E : Finset A} {a f : A → A}
    (ha : Stable a E) (hf : Stable f E) (h : ∀ b ∈ E, a b = f b) :
    classes E a = classes E f := by
  ext T
  simp only [mem_classes]
  refine and_congr_right fun hs => ?_
  apply forall_congr'
  intro b
  by_cases hb : b ∈ E
  · rw [h b hb]
  · have h1 : a b ∉ T := fun hh => hb ((ha _).mp (hs hh))
    have h2 : f b ∉ T := fun hh => hb ((hf _).mp (hs hh))
    simp only [h1,h2]

theorem graph_simple (h : ∀ b ∈ inside G S, p b = swapInside G S b) (i j : V) :
    (links Prod.fst (inside G S) p i j).card ≤ 1 := by
  have ht : links Prod.fst (inside G S) p i j ⊆ {(i,j)} := by
    rintro ⟨u,v⟩ hx
    obtain ⟨hx,hj⟩ := mem_filter.mp hx
    obtain ⟨hb,hi⟩ := mem_row.mp hx
    rw [h _ hb,swap_inside (mem_inside.mp hb)] at hj
    exact mem_singleton.mpr (Prod.ext hi hj)
  exact (card_le_card ht).trans_eq (card_singleton _)

local instance : DecidableEq (V × V) := Classical.typeDecidableEq _

def attachedMass (G : SimpleGraph V) (S : Finset V) (J : Finset (V × V))
    (p : V × V → V × V) :=
  ∑ X ∈ codes G S, ∑ R ∈ classes J p, wt (deg G)
    (occ Prod.fst (bits X ∪ R))

theorem attached_weight (G : SimpleGraph V) (X : Row V) (R : Finset (V × V)) :
    wt (deg G) (occ Prod.fst (bits X ∪ R)) = weight G (fun i => X i ∪ rows R i) := by
  rw [wt,weight]
  refine prod_congr rfl fun i _ => ?_
  rw [occ,atRow,row_count]
  congr 2
  ext j
  simp

end Schrijver.Network

import Schrijver.Fuse

/-! # Free ends at the independent vertices and their score requirements -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}

/-- Score requirements on the cross edges induced by directions inside W. -/
def required (B W : Finset V) (m : ℕ) (Y : Row V) (i : V) :=
  if i ∈ W then m-(Y i).card else if i ∈ B then m else 0

def pieces (B W : Finset V) (Y : Row V) :=
  (states (completeOn (B ∪ W)) W).filter (fun X => project (completeOn W) X = Y)

def filled (B W : Finset V) (Y : Row V) :=
  ((directed (completeOn (B ∪ W))).filter (Balanced (completeOn (B ∪ W)))).filter
    (fun X => project (completeOn W) X = Y)

@[simp] theorem mem_pieces : X ∈ pieces B W Y ↔
    Loop.State (completeOn (B ∪ W)) W X ∧ project (completeOn W) X = Y := by
  simp [pieces]

@[simp] theorem mem_filled : X ∈ filled B W Y ↔
    (Directs (completeOn (B ∪ W)) X ∧ Balanced (completeOn (B ∪ W)) X) ∧
      project (completeOn W) X = Y := by
  simp [filled]

def toB (B : Finset V) (X : Row V) : Row V := fun i => X i ∩ B

theorem pieces_info (hb : Disjoint B W) (hx : X ∈ pieces B W Y) (hi : i ∈ W) :
    X i = toB B X i ∪ Y i ∧ Disjoint (toB B X i) (Y i) := by
  obtain ⟨hs,rfl⟩ := mem_pieces.mp hx
  constructor
  · ext j
    rw [mem_union,toB,mem_inter,mem_project,complete_adj]
    have h : j ∈ X i → (i ∈ B ∪ W ∧ j ∈ B ∪ W ∧ i ≠ j) :=
      fun h => complete_adj.mp (mem_nbr.mp (hs.sub i h))
    simp only [mem_union] at h
    tauto
  · exact disjoint_left.mpr fun j hj hy =>
      disjoint_left.mp hb (mem_inter.mp hj).2 (mem_project.mp hy).2.2.1

theorem pieces_score (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
    (hx : X ∈ pieces B W Y) (hi : i ∈ W) :
    (toB B X i).card = required B W m Y i ∧ (Y i).card ≤ m := by
  have h := (mem_pieces.mp hx).1.bal i hi
  obtain ⟨he,hs⟩ := pieces_info hb hx hi
  rw [he,card_union_of_disjoint hs,complete_deg (mem_union_right B hi),hd] at h
  rw [required,if_pos hi]
  omega

theorem pieces_cap (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
    (hx : (pieces B W Y).Nonempty) (i : V) (hi : i ∈ W) : required B W m Y i ≤ B.card := by
  obtain ⟨X,hX⟩ := hx
  rw [← (pieces_score hb hd hX hi).1]
  exact card_le_card inter_subset_right

end Schrijver.Transfer

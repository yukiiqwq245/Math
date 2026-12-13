import Schrijver.RowExtreme
import Schrijver.StateFormula

/-! # The core and the complete graph on a block -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}

/-- A graph on the same ground type, retaining just the edges in S. -/
def inducedOn (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj i j := i ∈ S ∧ j ∈ S ∧ G.Adj i j
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

def completeOn (S : Finset V) := inducedOn ⊤ S

def core (B W : Finset V) : SimpleGraph V where
  Adj i j := (completeOn (B ∪ W)).Adj i j ∧ (i ∈ B ∨ j ∈ B)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [Fintype V] in
@[simp] theorem on_adj : (inducedOn G S).Adj i j ↔ i ∈ S ∧ j ∈ S ∧ G.Adj i j := Iff.rfl

omit [Fintype V] in
@[simp] theorem complete_adj :
    (completeOn S).Adj i j ↔ i ∈ S ∧ j ∈ S ∧ i ≠ j := by
  rw [completeOn,on_adj,SimpleGraph.top_adj]

omit [Fintype V] in
@[simp] theorem core_adj : (core B W).Adj i j ↔
    (i ∈ B ∪ W ∧ j ∈ B ∪ W ∧ i ≠ j) ∧ (i ∈ B ∨ j ∈ B) := by
  change (completeOn (B ∪ W)).Adj i j ∧ _ ↔ _
  rw [complete_adj]

theorem complete_near (G : SimpleGraph V) (S : Finset V) (i : V) :
    nbr (inducedOn G S) i = near G S i := by
  ext; simp

theorem complete_deg (hi : i ∈ U) : deg (completeOn U) i = U.card - 1 := by
  have he : nbr (completeOn U) i = U.erase i := by
    ext j
    simp [hi,ne_comm,and_comm]
  rw [deg,he,card_erase_of_mem hi]

theorem complete_off (hi : i ∉ U) : deg (completeOn U) i = 0 := by
  have he : nbr (completeOn U) i = ∅ := by ext; simp [hi]
  rw [deg,he,card_empty]

theorem complete_even (hu : U.card = d+1) (hd : Even d) :
    EvenDegrees (completeOn U) := by
  intro i
  by_cases hi : i ∈ U
  · rwa [complete_deg hi,hu,Nat.add_sub_cancel]
  · simp [complete_off hi]

theorem core_board (h : Disjoint B W) : Board (core B W) B W := by
  refine ⟨h,?_,?_⟩
  · intro i hi
    have hn : i ∉ B := disjoint_right.mp h hi
    ext j
    rw [mem_nbr,core_adj]
    refine ⟨fun hh => hh.2.resolve_left hn,fun hj => ?_⟩
    exact ⟨⟨mem_union_right _ hi,mem_union_left _ hj,fun e => hn (e.symm ▸ hj)⟩,Or.inr hj⟩
  · intro i hi j hj hn
    refine ⟨hn,fun x hx => ?_⟩
    simp [hi,hj,hx.1.symm,hx.2.symm]

omit [Fintype V] in
theorem complete_split (B W : Finset V) (i j : V) :
    (completeOn (B ∪ W)).Adj i j ↔ (core B W).Adj i j ∨ (completeOn W).Adj i j := by
  simp only [complete_adj,core_adj,mem_union]
  tauto

omit [Fintype V] in
theorem no_cross (h : Disjoint B W) (he : (core B W).Adj i j) :
    ¬(completeOn W).Adj i j := by
  intro hx
  exact he.2.elim (fun hh => disjoint_left.mp h hh hx.1)
    (fun hh => disjoint_left.mp h hh hx.2.1)

end Schrijver.Transfer

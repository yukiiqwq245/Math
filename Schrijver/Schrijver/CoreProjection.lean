import Schrijver.InternalBound
import Schrijver.TwinSet

/-! # Projecting the active orientations onto a complete core -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Transfer Scalar

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
  {i j u v : V} {X Y Z D : Row V} {d m c : ℕ}

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem within : B ∪ W ⊆ S := union_subset h.toBlock.sub h.row_sub

theorem order : (B ∪ W).card = d+1 := by
  rw [card_union_of_disjoint h.sep,add_comm,h.total]

theorem all_full (he : EvenDegrees G) (hi : i ∈ B ∪ W) : Full G S i :=
  (mem_union.mp hi).elim (h.full i) (fun hi => (h.capacities he hi).1)

theorem core_nbr (hi : i ∈ B) : nbr (core B W) i = nbr G i := by
  ext j
  have hs := h.closed_neighbourhood hi
  rw [mem_nbr,core_adj,← hs]
  simp only [hi,true_or,and_true,mem_insert,mem_nbr,true_and]
  have hh : G.Adj i j → i ≠ j := fun e => e.ne
  grind

theorem core_sub : core B W ≤ G := by
  intro i j e
  rcases e.2 with hi|hj
  · exact mem_nbr.mp (show j ∈ nbr G i by rw [← h.core_nbr hi]; exact mem_nbr.mpr e)
  exact (mem_nbr.mp (show i ∈ nbr G j by rw [← h.core_nbr hj]; exact mem_nbr.mpr e.symm)).symm

theorem core_inside : core B W ≤ inducedOn G S :=
  fun _ _ e => ⟨h.within e.1.1,h.within e.1.2.1,h.core_sub e⟩

theorem project_state (hx : State G S X) :
    Directs (core B W) (project (core B W) X) := by
  refine Transfer.of_flip (fun _ _ h => (mem_project.mp h).2) ?_
  intro i j e
  rw [mem_project,mem_project,and_iff_left e,and_iff_left e.symm]
  exact hx.flip _ _ (mem_near.mpr (h.core_inside e))

theorem whole_row (hx : State G S X) (hi : i ∈ B) :
    project (core B W) X i = X i := by
  rw [project,h.core_nbr hi,inter_eq_left.mpr (hx.sub i)]

theorem incident_row (X : Row V) (hi : i ∈ W) :
    project (core B W) X i = X i ∩ B := by
  rw [project,(core_board h.sep).row _ hi]

theorem first_scores (hx : State G S X) (i : V) (hi : i ∈ B) :
    (project (core B W) X i).card = d/2 := by
  rw [h.whole_row hx hi]
  have ht := hx.bal i (h.toBlock.sub hi)
  rw [h.toBlock.deg_eq hi] at ht
  omega

theorem extra_score (he : EvenDegrees G) (hx : State G S X) (hi : i ∈ W) :
    (project (core B W) X i).card ≤ deg G i / 2 ∧
    deg G i / 2 ≤ (project (core B W) X i).card + (deg G i - B.card) := by
  rw [h.incident_row X hi]
  have hz := hx.bal i (h.row_sub hi)
  have ha := (h.capacities he hi).2.1
  have hs : X i \ B ⊆ nbr G i \ B := fun j hh =>
    mem_sdiff.mpr ⟨hx.sub i (mem_sdiff.mp hh).1,(mem_sdiff.mp hh).2⟩
  have hc := card_le_card hs
  rw [card_sdiff_of_subset (h.sub hi),← deg] at hc
  have hh := card_sdiff_add_card_inter (X i) B
  omega

end TwinSet

end Schrijver.Loop

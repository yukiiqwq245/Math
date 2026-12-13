import Schrijver.FrameMass
import Schrijver.ExitShape
import Schrijver.NetworkBound

/-! # The labelled boundary of an active block -/
noncomputable section
namespace Schrijver.Subdivision
open Real Finset Port Loop Network Sum
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
  {p : V × V → V × V}


variable {Y' : Row (Node V)}

def boundary (G : SimpleGraph V) (U : Finset V) :=
  (flags G).filter fun b => b.1 ∈ U ∧ b.2 ∉ U

@[simp] theorem boundary_mem : (i,j) ∈ boundary G U ↔ G.Adj i j ∧ i ∈ U ∧ j ∉ U :=
  by simp [boundary]

theorem boundary_row (G : SimpleGraph V) (hi : i ∈ U) :
    rows (boundary G U) i = nbr G i \ U := by
  ext j
  simp [hi]

theorem occ_eq (J : Finset (V × V)) (i : V) : occ Prod.fst J i = (rows J i).card :=
  row_count J i

theorem boundary_frame (G : SimpleGraph V) (U : Finset V) : Frame G U (boundary G U) := by
  refine ⟨fun _ h => (mem_filter.mp h).2.1,fun _ h => (mem_filter.mp h).2.2,?_⟩
  intro i hi
  rw [size,near,if_pos hi,occ_eq,boundary_row _ hi,add_comm,card_sdiff_add_card_inter]
  rfl

namespace BlockEnd
variable (h : TwinSet G S B W d)
include h

theorem meets (hb : b ∈ boundary G (B ∪ W)) : b.1 ∈ W := by
  obtain ⟨e,h1,h2⟩ := mem_filter.mp hb
  refine (mem_union.mp h1).resolve_left (fun hx => h2 ?_)
  rw [← h.closed_neighbourhood hx]
  exact mem_insert_of_mem (mem_nbr.mpr (mem_flags.mp e))

theorem capacity (hi : i ∈ W) :
    size G W i + occ Prod.fst (boundary G (B ∪ W)) i + B.card = deg G i := by
  have hh := (boundary_frame G (B ∪ W)).filled i (mem_union_right _ hi)
  have hv : near G (B ∪ W) i = B ∪ near G W i := by
    ext j
    have ht : j ∈ B → G.Adj i j := fun hj => mem_nbr.mp (h.sub hi hj)
    simp only [mem_near,mem_union,hi]
    tauto
  have hd : Disjoint B (near G W i) :=
    h.sep.mono_right (fun _ hx => (mem_near.mp hx).2.1)
  rw [size,hv,card_union_of_disjoint hd,← size] at hh
  omega

theorem width (hi : i ∈ W) :
    occ Prod.fst (boundary G (B ∪ W)) i ≤ (exterior G B W).card := by
  have := h.total
  rw [occ_eq,boundary_row G (mem_union_right B hi)]
  exact ext_bound G B hi

theorem cut_card : (boundary G (B ∪ W)).card = cutSize G B W := by
  let J := boundary G (B ∪ W)
  have ht : J.card = ∑ i, (rows J i).card := by rw [← Transfer.bits_total,bits_rows]
  have hh : ∑ i ∈ W, (rows J i).card = ∑ i, (rows J i).card := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    rw [eq_empty_of_forall_notMem (s:=rows J i) (fun j hj => hi (meets h (mem_rows.mp hj))),card_empty]
  rw [ht,← hh,cutSize]
  exact sum_congr rfl fun i hi => congrArg card (boundary_row G (mem_union_right B hi))

end BlockEnd

end Schrijver.Subdivision

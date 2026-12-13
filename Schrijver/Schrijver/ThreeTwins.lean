import Schrijver.TwinSet
import Schrijver.TriangleBound

/-! # Three common neighbours force a component with one missing triangle -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem missing (he : EvenDegrees G) (hc : G.Preconnected) (ht : W.card = 3) :
    S = univ ∧ Fintype.card V = d+1 ∧ Triangle.Missing G W := by
  have h1 (i) (hi : i ∈ W) : nbr G i = B := by
    have ht' := h.total
    have hd := (h.capacities he hi).2.2
    have hh := card_pos.mpr h.members
    exact (eq_of_subset_of_card_le (h.sub hi) (by rw [← deg]; omega)).symm
  have h2 : ClosedPart G (fun i => i ∈ B ∪ W) := by
    intro i j e hi
    rcases mem_union.mp hi with hb|hw
    · rw [← h.closed_neighbourhood hb]
      exact mem_insert_of_mem (mem_nbr.mpr e)
    · exact mem_union_left _ ((h1 _ hw) ▸ mem_nbr.mpr e)
  obtain ⟨v,hv⟩ := h.members
  have h3 (i : V) : i ∈ B ∪ W := propagate (v:=v) hc h2 (mem_union_left _ hv) i
  have h4 := eq_univ_iff_forall.mpr h3
  refine ⟨eq_univ_iff_forall.mpr (fun i => union_subset h.toBlock.sub h.row_sub (h3 i)),?_,?_⟩
  · rw [← card_univ,← h4,card_union_of_disjoint h.sep,add_comm,h.total]
  intro i j
  rw [SimpleGraph.compl_adj]
  have hb (x y : V) (hx : x ∈ B) (hxy : x ≠ y) : G.Adj x y := by
    have hh := h3 y
    rw [← h.closed_neighbourhood hx,mem_insert,mem_nbr] at hh
    exact hh.resolve_left hxy.symm
  constructor
  · rintro ⟨e,n⟩
    exact ⟨e,(mem_union.mp (h3 i)).resolve_left (fun hi => n (hb _ _ hi e)),
      (mem_union.mp (h3 j)).resolve_left (fun hj => n (hb _ _ hj e.symm).symm)⟩
  · rintro ⟨e,hi,hj⟩
    exact ⟨e,fun ha => h.not_mem hj ((h1 i hi) ▸ mem_nbr.mpr ha)⟩

theorem tri_gain (he : EvenDegrees G) (hc : G.Preconnected) (ht : W.card = 3)
    (hd : 4 ≤ d) (hf : price d ≤ price (d-2)) : 0 < slack G price univ := by
  obtain ⟨_,hn,hm⟩ := h.missing he hc ht
  have hh := hm.bound ht hn hd (h.toBlock.even he) hf
  rw [slack_formula he]
  exact sub_pos.mpr (Real.log_lt_log (eps_pos he) hh)

end TwinSet

end Schrijver.Loop

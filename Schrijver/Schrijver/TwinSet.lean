import Schrijver.SameRows

/-! # Closed neighbourhoods in an irreducible block -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

structure TwinSet (G : SimpleGraph V) (S B W : Finset V) (d : ℕ) : Prop
    extends Block G S B d where
  rows : ∀ i ∈ B, row G S B i = W
  size_bound : 3 ≤ W.card

theorem Residual.twins (h : Residual G p S B d) (he : EvenDegrees G) (hp : Above G p) :
    ∃ W, TwinSet G S B W d := by
  obtain ⟨v,hv⟩ := h.members
  have hh := fun i hi => h.same he hp i hi v hv
  exact ⟨_,h.toBlock,hh,(h.toBlock.homogeneous he hv (h.rows v hv) hh).2⟩

namespace TwinSet

variable (h : TwinSet G S B W d)
include h

theorem total : W.card + B.card = d+1 := by
  obtain ⟨v,hv⟩ := h.members
  rw [← h.rows _ hv]
  exact h.toBlock.row_size hv

theorem row_near (hv : v ∈ B) (hi : i ∈ W) : i ∈ near G S v :=
  (mem_row.mp (show i ∈ row G S B v by rwa [h.rows _ hv])).1

theorem row_sub : W ⊆ S := by
  obtain ⟨v,hv⟩ := h.members
  exact fun i hi => (mem_near.mp (h.row_near hv hi)).2.1

theorem not_mem (hi : i ∈ W) : i ∉ B := by
  obtain ⟨v,hv⟩ := h.members
  rw [← h.rows _ hv] at hi
  exact (mem_row.mp hi).2

theorem sep : Disjoint B W := disjoint_left.mpr fun _ hb hw => h.not_mem hw hb

theorem sub (hi : i ∈ W) : B ⊆ nbr G i :=
  fun _ hv => mem_nbr.mpr (mem_near.mp (h.row_near hv hi)).2.2.symm

theorem capacities (he : EvenDegrees G) (hi : i ∈ W) :
    Full G S i ∧ B.card ≤ deg G i ∧ deg G i ≤ d-2 := by
  obtain ⟨v,hv⟩ := h.members
  have hm : i ∈ row G S B v := by rwa [h.rows _ hv]
  exact ⟨(h.outside _ hv _ hm).1,card_le_card (h.sub hi),(h.toBlock.row_deg he hv hm).2.1⟩

theorem split_near (hv : v ∈ B) :
    near G S v = B.erase v ∪ W := by
  rw [← h.rows _ hv,← h.toBlock.inside hv,row]
  ext x
  simp only [mem_inter,mem_union,mem_sdiff]
  tauto

theorem closed_neighbourhood (hv : v ∈ B) :
    insert v (nbr G v) = B ∪ W := by
  rw [← near_eq (h.full _ hv),h.split_near hv,← insert_union,insert_erase hv]

end TwinSet

end Schrijver.Loop

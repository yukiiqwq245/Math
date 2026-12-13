import Schrijver.DenseBlock
import Schrijver.CoreBalance

/-! # The cuts of a dense block -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

open Transfer


def cutSize (G : SimpleGraph V) (B W : Finset V) :=
  ∑ i ∈ W, (exits G B W i).card

def exterior (G : SimpleGraph V) (B W : Finset V) :=
  W.biUnion (exits G B W)

theorem ext_bound (G : SimpleGraph V) (B : Finset V) (hi : i ∈ W) :
    (exits G B W i).card ≤ (exterior G B W).card :=
  card_le_card fun _ hj => mem_biUnion.mpr ⟨i,hi,hj⟩

theorem missed_plus_near (G : SimpleGraph V) (hi : i ∈ W) :
    (missed G W i).card + size G W i = W.card - 1 := by
  have h := card_sdiff_add_card_inter (W.erase i) (nbr G i)
  have hn : W.erase i ∩ nbr G i = near G W i := by
    ext j
    rw [mem_near,mem_inter,mem_erase,mem_nbr]
    exact ⟨fun ⟨⟨_,a⟩,b⟩ => ⟨hi,a,b⟩,fun ⟨_,a,b⟩ => ⟨⟨b.ne',a⟩,b⟩⟩
  rwa [hn,card_erase_of_mem hi] at h

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem miss_sum (he : EvenDegrees G) :
    deficit G W d + cutSize G B W + 2*edges G W = 2*pairsIn W := by
  rw [deficit,cutSize,← link_total,link_sum G (show W ⊆ W from le_rfl),
    ← sum_add_distrib,← sum_add_distrib,pairs_double,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun i hi => ?_
  have h1 := h.miss_count hi
  have h2 := missed_plus_near G hi
  have h3 := (h.capacities he hi).2.2
  omega

theorem cut_even (he : EvenDegrees G) : Even (cutSize G B W) := by
  obtain ⟨m,hm⟩ := h.even_deficit he
  have := h.miss_sum he
  exact ⟨pairsIn W - edges G W - m,by omega⟩

theorem all_of_zero (hc : G.Preconnected) (hz : cutSize G B W = 0) :
    B ∪ W = univ ∧ S = univ ∧ Fintype.card V = d+1 := by
  have hh : ClosedPart G (fun i => i ∈ B ∪ W) := by
    intro i j e hi
    rcases mem_union.mp hi with hB | hW
    · rw [← h.closed_neighbourhood hB]
      exact mem_insert_of_mem (mem_nbr.mpr e)
    · by_contra hj
      have hn : (exits G B W i).Nonempty := ⟨j,mem_sdiff.mpr ⟨mem_nbr.mpr e,hj⟩⟩
      have hf : (exits G B W i).card ≤ cutSize G B W :=
        single_le_sum (f:=fun i => (exits G B W i).card) (fun _ _ => Nat.zero_le _) hW
      exact (card_pos.mpr hn).not_ge (hf.trans_eq hz)
  obtain ⟨v,hv⟩ := h.members
  have hu : B ∪ W = univ := eq_univ_iff_forall.mpr fun j =>
    propagate (v:=v) hc hh (mem_union_left _ hv) j
  exact ⟨hu,eq_univ_of_forall (fun j => h.within (hu ▸ mem_univ j)),
    by rw [← card_univ,← hu,h.order]⟩

end TwinSet

end Schrijver.Loop

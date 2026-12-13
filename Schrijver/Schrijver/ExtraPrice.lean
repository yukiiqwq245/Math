import Schrijver.PartialGain

/-! # Keeping the exact contribution of a full neighbourhood -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

variable {U : Finset V}

def bonusAt (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) (i : V) :=
  if i ∈ S ∧ Full G S i then p (deg G i) - potential (deg G i) else 0

theorem bonus_sum (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) :
    slack G p S - slack G potential S = ∑ i, bonusAt G p S i := by
  rw [slack,slack,sub_sub_sub_cancel_right,budget,budget,← sum_sub_distrib]
  rw [← sum_subset (subset_univ S) (f:=bonusAt G p S)
    (fun i _ hi => by simp [bonusAt,hi])]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : size G S i = deg G i <;> simp [term,bonusAt,Full,h,hi]

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem bonus_drop (he : EvenDegrees G) (hu : U ⊆ B) (hn : U.Nonempty)
    (p : ℕ → ℝ) :
    slack G p S - slack G p (S \ U) =
      slack G potential S - slack G potential (S \ U) +
        B.card * (p d - potential d) +
        ∑ i ∈ W, (p (deg G i) - potential (deg G i)) := by
  have hx : 0 < U.card := card_pos.mpr hn
  have hl := card_le_card hu
  have hd : 0 < d := by have := h.total; have := h.size_bound; omega
  have h1 (i) (hi : i ∈ B) :
      bonusAt G p S i - bonusAt G p (S \ U) i = p d - potential d := by
    rw [bonusAt,if_pos ⟨h.toBlock.sub hi,h.full _ hi⟩,bonusAt,if_neg,h.toBlock.deg_eq hi,sub_zero]
    rintro ⟨hs,hf⟩
    rw [Full,h.changes hu (mem_sdiff.mpr ⟨hi,(mem_sdiff.mp hs).2⟩),
      h.toBlock.deg_eq hi] at hf
    omega
  have h2 (i) (hi : i ∈ W) :
      bonusAt G p S i - bonusAt G p (S \ U) i = p (deg G i) - potential (deg G i) := by
    obtain ⟨hf,ha,_⟩ := h.capacities he hi
    rw [bonusAt,if_pos ⟨h.row_sub hi,hf⟩,bonusAt,if_neg,sub_zero]
    rintro ⟨_,hh⟩
    rw [Full,h.changes_row he hu hi] at hh
    omega
  have h3 (i) (_ : i ∈ (univ : Finset V)) (hi : i ∉ B ∪ W) :
      bonusAt G p S i - bonusAt G p (S \ U) i = 0 := by
    have hv : i ∉ U := fun hj => hi (mem_union_left _ (hu hj))
    have hn' : Disjoint (near G S i) U := by
      apply disjoint_left.mpr
      intro v hn' hv'
      apply hi
      rw [← h.closed_neighbourhood (hu hv')]
      exact mem_insert_of_mem (mem_nbr.mpr (mem_near.mp hn').2.2.symm)
    have heq : Full G (S \ U) i ↔ Full G S i := by
      rw [Full,Full,size,size,near_diff hv,sdiff_eq_self_of_disjoint hn']
    by_cases hf : Full G S i <;> simp [bonusAt,hv,heq,hf]
  have hb := congrArg₂ (· - ·) (bonus_sum G p S) (bonus_sum G p (S \ U))
  rw [← sum_sub_distrib,← sum_subset (subset_univ (B ∪ W)) h3,sum_union h.sep,
      sum_congr rfl h1,sum_congr rfl h2,sum_const,nsmul_eq_mul] at hb
  linarith only [hb]

end TwinSet

end Schrijver.Loop

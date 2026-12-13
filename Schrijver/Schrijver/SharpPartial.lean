import Schrijver.SharpSecond

/-! # Summing the extra gain through any stopping point -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
variable {U : Finset V}

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem stronger_later (he : EvenDegrees G) (hp : Above G p) (hu : U ⊆ B) (hj : U.Nonempty)
    (hv : v ∈ B \ U) (hl : 4 ≤ B.card) :
    (∑ i ∈ W, (plusQ d (U.card+1) (deg G i)-plusQ d U.card (deg G i))) ≤
      gain G p (S \ U) v := by
  by_cases hc : U.card = 1
  · exact h.second_bound he hp hu hj hv hc hl
  have hc' : 2 ≤ U.card := by have := card_pos.mpr hj; omega
  simp only [plusQ,if_pos hc',if_pos (by omega : 2 ≤ U.card+1),add_sub_add_right_eq_sub]
  exact h.later_bound he hp hu hj hv

theorem stronger_partial (he : EvenDegrees G) (hp : Above G p) (hl : 4 ≤ B.card)
     (hu : U ⊆ B) (hn : U.Nonempty) :
    -alpha d + (∑ i ∈ W, plusQ d U.card (deg G i)) ≤ slack G p S - slack G p (S \ U) := by
  induction U using Finset.induction_on with
  | empty => exact (not_nonempty_empty hn).elim
  | @insert v U hv ih =>
    obtain ⟨hv',hu'⟩ := insert_subset_iff.mp hu
    have hd : 1 ≤ d := by have := h.total; have := h.size_bound; omega
    have hs : S \ insert v U = (S \ U).erase v := by
      ext i
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [hs,card_insert_of_notMem hv]
    by_cases h0 : U.Nonempty
    · have h1 := ih hu' h0
      have h2 := h.stronger_later he hp hu' h0 (mem_sdiff.mpr ⟨hv',hv⟩) hl
      rw [sum_sub_distrib,gain] at h2
      linarith only [h1,h2]
    · rw [not_nonempty_iff_eq_empty.mp h0,card_empty,sdiff_empty]
      have h1 (i) (hi : i ∈ W) : plusQ d 1 (deg G i) = beta (deg G i)-beta d :=
        by simpa [plusQ] using q_one (a:=deg G i) hd
             (by have := (h.capacities he hi).2.1; have := card_pos.mpr h.members; omega)
      rw [Nat.zero_add,sum_congr rfl h1]
      exact h.first_bound he hp hv'

end TwinSet

end Schrijver.Loop

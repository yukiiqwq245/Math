import Schrijver.Shares

/-! # Telescoping over an arbitrary nonempty subset of the clique -/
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

theorem partial_gain (he : EvenDegrees G) (hp : Above G p) (hu : U ⊆ B) (hn : U.Nonempty) :
    -alpha d + (∑ i ∈ W, Q d U.card (deg G i)) ≤ slack G p S - slack G p (S \ U) := by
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
      have h2 := h.later_bound he hp hu' h0 (mem_sdiff.mpr ⟨hv',hv⟩)
      rw [sum_sub_distrib,gain] at h2
      linarith only [h1,h2]
    · rw [not_nonempty_iff_eq_empty.mp h0,card_empty,sdiff_empty]
      have h1 (i) (hi : i ∈ W) : Q d 1 (deg G i) = beta (deg G i)-beta d :=
        q_one hd (by have := (h.capacities he hi).2.1; have := card_pos.mpr h.members; omega)
      rw [Nat.zero_add,sum_congr rfl h1]
      exact h.first_bound he hp hv'

theorem remove (he : EvenDegrees G) (hp : Above G p) {t : ℕ}
    (ht : 1 ≤ t) (hu : t ≤ B.card)
    (hq : alpha d < ∑ i ∈ W, Q d t (deg G i)) : Descends G p S := by
  obtain ⟨U,hU,hc⟩ := exists_subset_card_eq hu
  have hn : U.Nonempty := card_pos.mp (ht.trans_eq hc.symm)
  have hh := h.partial_gain he hp hU hn
  rw [hc] at hh
  have h1 : slack G p (S \ U) < slack G p S := by linarith only [hh,hq]
  have h2 : (S \ U).card < S.card := by
    rw [card_sdiff_of_subset (hU.trans h.toBlock.sub),hc]
    have := hu.trans (card_le_card h.toBlock.sub)
    omega
  exact ⟨_,h2,h1.le,fun _ => h1⟩

end TwinSet

end Schrijver.Loop

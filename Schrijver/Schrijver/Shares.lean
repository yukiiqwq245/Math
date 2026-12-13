import Schrijver.Shrink
import Schrijver.CorrCost

/-! # Summing the vertex contributions at every step after the first -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
variable {U : Finset V}

def share (G : SimpleGraph V) (S : Finset V) (v i : V) :=
  term potential (deg G v) (size G S v)/size G S v + coeff G S i - individual G S v i

theorem sum_share (he : EvenDegrees G) (hp : Above G p) (hv : v ∈ S)
    (hn : 0 < size G S v) :
    (∑ i ∈ near G S v, share G S v i) ≤ gain G p S v := by
  have h0 : (size G S v:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [share,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    show (near G S v).card = size G S v from rfl,mul_div_cancel₀ _ h0]
  linarith only [gain_lb hp hv,cost_near he S v]

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem later_bound (he : EvenDegrees G) (hp : Above G p) (hu : U ⊆ B) (hj : U.Nonempty)
    (hv : v ∈ B \ U) :
    (∑ i ∈ W, (Q d (U.card+1) (deg G i)-Q d U.card (deg G i))) ≤
      gain G p (S \ U) v := by
  have h1 := (mem_sdiff.mp hv).1
  have h2 := h.toBlock.deg_eq h1
  have h3 := h.changes hu hv
  have h4 : v ∈ S \ U := mem_sdiff.mpr ⟨h.toBlock.sub h1,(mem_sdiff.mp hv).2⟩
  have hs : W ⊆ near G (S \ U) v := by rw [h.after hu hv]; exact subset_union_right
  have hn : 0 < size G (S \ U) v :=
    lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0 < 3) h.size_bound) (card_le_card hs)
  have hh := sum_share he hp h4 hn
  refine le_trans ?_ hh
  refine le_trans (b:=(∑ i ∈ W, share G (S \ U) v i)) (sum_le_sum ?_) ?_
  · intro i hi
    obtain ⟨_,_,hl⟩ := h.capacities he hi
    rw [q_succ,add_sub_cancel_left]
    exact active_corr (card_pos.mpr hj) h2 h3 (hs hi) (h.changes_row he hu hi)
      (hl.trans (Nat.sub_le _ _))
  · apply sum_le_sum_of_subset_of_nonneg hs
    intro i hi ho
    have hi' := hi
    rw [h.after hu hv] at hi'
    have hm := (mem_erase.mp ((mem_union.mp hi').resolve_right ho)).2
    have hh' := h.toBlock.deg_eq (mem_sdiff.mp hm).1
    have hb := active_corr (card_pos.mpr hj) h2 h3 hi
      ((h.changes hu hm).trans (by rw [hh'])) hh'.le
    rw [hh',all_eq] at hb
    exact hb

end TwinSet

end Schrijver.Loop

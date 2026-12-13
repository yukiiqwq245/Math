import Schrijver.SharpPartial
import Schrijver.Precise

/-! # A refined test for partial deletion using the exact tournament price -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}


variable {U : Finset V}

def improved (d t a : ℕ) := adjusted d t a + corr d a/4

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem stronger_precise (he : EvenDegrees G) (hl : 4 ≤ B.card) (hu : U ⊆ B) (hn : 2 ≤ U.card) :
    -loss d + (∑ i ∈ W, improved d U.card (deg G i)) ≤
      slack G price S - slack G price (S \ U) := by
  have hh := h.stronger_partial he (proxy_above G) hl hu (card_pos.mp (by omega))
  have h1 : (W.card:ℝ) + B.card = d+1 := by exact_mod_cast h.total
  rw [h.bonus_drop he hu (card_pos.mp (by omega))]
  simp only [plusQ,if_pos hn,sum_add_distrib] at hh
  simp only [improved,loss,adjusted,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,surplus]
  rw [← h1]
  linarith only [hh]

theorem improved_move (he : EvenDegrees G) {t : ℕ} (hl : 4 ≤ B.card) (ht : 2 ≤ t) (hu : t ≤ B.card)
    (hq : loss d < ∑ i ∈ W, improved d t (deg G i)) : Descends G price S := by
  obtain ⟨U,hU,hc⟩ := exists_subset_card_eq hu
  have hn : 2 ≤ U.card := ht.trans_eq hc.symm
  have hh := h.stronger_precise he hl hU hn
  rw [hc] at hh
  have h1 : slack G price (S \ U) < slack G price S := by linarith only [hh,hq]
  have h2 : (S \ U).card < S.card := by
    rw [card_sdiff_of_subset (hU.trans h.toBlock.sub),hc]
    have := hu.trans (card_le_card h.toBlock.sub)
    omega
  exact ⟨_,h2,h1.le,fun _ => h1⟩

theorem improved_uniform (he : EvenDegrees G) {t k : ℕ} (hl : 4 ≤ B.card) (ht : 2 ≤ t) (hu : t ≤ B.card)
    (hk : k ≤ W.card) (hv : 0 < k) (hloss : 0 ≤ loss d)
    (hq : ∀ i ∈ W, loss d < k * improved d t (deg G i)) : Descends G price S := by
  refine h.improved_move he hl ht hu ?_
  have hh := sum_lt_sum_of_nonempty (card_pos.mp (hv.trans_le hk)) hq
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ W.card by exact_mod_cast hk) hloss) hh) (by positivity)

end TwinSet

end Schrijver.Loop

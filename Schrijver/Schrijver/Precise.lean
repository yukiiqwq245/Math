import Schrijver.ExtraPrice

/-! # Using the full price in a partial deletion -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

variable {U : Finset V}

def surplus (d : ℕ) := price d - potential d
def loss (d : ℕ) := alpha d - ((d:ℝ)+1)*surplus d
def adjusted (d t a : ℕ) := Q d t a + surplus a - surplus d

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem precise (he : EvenDegrees G) (hu : U ⊆ B) (hn : U.Nonempty) :
    -loss d + (∑ i ∈ W, adjusted d U.card (deg G i)) ≤
      slack G price S - slack G price (S \ U) := by
  have hh := h.partial_gain he (proxy_above G) hu hn
  have h1 : (W.card:ℝ) + B.card = d+1 := by exact_mod_cast h.total
  rw [h.bonus_drop he hu hn]
  simp only [loss,adjusted,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,surplus]
  rw [← h1]
  linarith only [hh]

theorem move (he : EvenDegrees G) {t : ℕ} (ht : 1 ≤ t) (hu : t ≤ B.card)
    (hq : loss d < ∑ i ∈ W, adjusted d t (deg G i)) : Descends G price S := by
  obtain ⟨U,hU,hc⟩ := exists_subset_card_eq hu
  have hn : U.Nonempty := card_pos.mp (ht.trans_eq hc.symm)
  have hh := h.precise he hU hn
  rw [hc] at hh
  have h1 : slack G price (S \ U) < slack G price S := by linarith only [hh,hq]
  have h2 : (S \ U).card < S.card := by
    rw [card_sdiff_of_subset (hU.trans h.toBlock.sub),hc]
    have := hu.trans (card_le_card h.toBlock.sub)
    omega
  exact ⟨_,h2,h1.le,fun _ => h1⟩

theorem uniform_move (he : EvenDegrees G) {t k : ℕ} (ht : 1 ≤ t) (hu : t ≤ B.card)
    (hk : k ≤ W.card) (hv : 0 < k) (hl : 0 ≤ loss d)
    (hq : ∀ i ∈ W, loss d < k * adjusted d t (deg G i)) : Descends G price S := by
  refine h.move he ht hu ?_
  have hh := sum_lt_sum_of_nonempty (card_pos.mp (hv.trans_le hk)) hq
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ W.card by exact_mod_cast hk) hl) hh) (by positivity)

end TwinSet

end Schrijver.Loop

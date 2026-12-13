import Schrijver.ExitShape

/-! # The complete price is only needed at the degrees of full vertices -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

/-- Exact complete-graph contributions up to degree 18, with the
elementary expression used at every higher degree. -/
def hybrid (d : ℕ) := if d ≤ 18 then price d else potential d

theorem hybrid_above (he : EvenDegrees G) : Above G hybrid := by
  intro i
  unfold hybrid
  split
  · exact price_above (he i) (enough_upto18 (he i) ‹_›)
  · exact le_rfl

def ExactSmall (p : ℕ → ℝ) : Prop := ∀ d, d ≤ 18 → p d = price d
theorem hybrid_low : ExactSmall hybrid := fun _ hd => if_pos hd

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem fixed_gain (he : EvenDegrees G) (hx : ExactSmall p) (hd : d ≤ 18)
    {U : Finset V} (hu : U ⊆ B) (hn : U.Nonempty) :
    slack G p S - slack G p (S \ U) = slack G price S - slack G price (S \ U) := by
  rw [h.bonus_drop he hu hn p,h.bonus_drop he hu hn price,hx _ hd]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [hx _ (((h.capacities he hi).2.2.trans (Nat.sub_le d 2)).trans hd)]

theorem exact_thin (he : EvenDegrees G) (hp : Above G p)
    (hm : 4 ≤ d) (hk : W.card ≤ 4) (hx : price d ≤ p d) (hy : price d < p (d-2)) :
    Descends G p S := by
  have hs := h.total
  have hc (i : V) (hi : i ∈ W) : deg G i = d-2 := by
    obtain ⟨_,ha,hb⟩ := h.capacities he hi
    obtain ⟨k,hk⟩ := he i
    obtain ⟨m,hm⟩ := h.toBlock.even he
    omega
  have ha := h.core_budget he hp
  have hb := h.thin_cost he hm hc (by omega)
  have hk : 0 < W.card := lt_of_lt_of_le (by decide : 0<3) h.size_bound
  have hs : (W.card:ℝ) + B.card = d+1 := by exact_mod_cast h.total
  have hh : W.card * price d < W.card * p (d-2) :=
    mul_lt_mul_of_pos_left hy (by exact_mod_cast hk)
  rw [sum_congr rfl (fun _ hi => congrArg p (hc _ hi)),sum_const,nsmul_eq_mul] at ha
  rw [← hs] at hb
  have h1 : slack G p (S \ (B ∪ W)) < slack G p S := by
    rw [slack,slack]
    linarith only [ha,hb,hh,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) B.card)]
  have h2 : (S \ (B ∪ W)).card < S.card := by
    rw [card_sdiff_of_subset h.within,h.order]
    have hv := card_le_card h.within
    rw [h.order] at hv
    omega
  exact ⟨_,h2,h1.le,fun _ => h1⟩

theorem exact_partial (he : EvenDegrees G) (hx : ExactSmall p) (hd : d ≤ 18)
    {t k : ℕ} {Q₀ : ℕ → ℕ → ℕ → ℝ} (ht : 1 ≤ t) (hu : t ≤ B.card)
    (hk : k ≤ W.card) (hv : 0 < k) (hloss : 0 ≤ loss d)
    (hq : ∀ i ∈ W, loss d < k * Q₀ d t (deg G i))
    (hg : ∀ U ⊆ B, U.card = t → -loss d + (∑ i ∈ W, Q₀ d t (deg G i)) ≤
      slack G price S - slack G price (S \ U)) : Descends G p S := by
  have hh := sum_lt_sum_of_nonempty (card_pos.mp (hv.trans_le hk)) hq
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
  have hz : loss d < ∑ i ∈ W, Q₀ d t (deg G i) := by
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ W.card by exact_mod_cast hk) hloss) hh)
      (by positivity)
  obtain ⟨U,hU,hc⟩ := exists_subset_card_eq hu
  have hn : U.Nonempty := card_pos.mp (ht.trans_eq hc.symm)
  have h1 : slack G p (S \ U) < slack G p S := by
    rw [← sub_pos, h.fixed_gain he hx hd hU hn]
    exact lt_of_lt_of_le (by linarith only [hz]) (hg U hU hc)
  have h2 : (S \ U).card < S.card := by
    rw [card_sdiff_of_subset (hU.trans h.toBlock.sub),hc]
    have := hu.trans (card_le_card h.toBlock.sub)
    omega
  exact ⟨_,h2,h1.le,fun _ => h1⟩

theorem exact_improved (he : EvenDegrees G) (hx : ExactSmall p) (hd : d ≤ 18)
    {t k : ℕ} (hl : 4 ≤ B.card) (ht : 2 ≤ t) (hu : t ≤ B.card)
    (hk : k ≤ W.card) (hv : 0 < k) (hloss : 0 ≤ loss d)
    (hq : ∀ i ∈ W, loss d < k * improved d t (deg G i)) : Descends G p S := by
  apply h.exact_partial he hx hd (Q₀:=improved) (by omega) hu hk hv hloss hq
  intro U hU hc
  rw [← hc]
  exact h.stronger_precise he hl hU (ht.trans_eq hc.symm)

end TwinSet

end Schrijver.Loop

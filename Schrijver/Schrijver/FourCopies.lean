import Schrijver.PartialGain
import Schrijver.ThreeTwins
import Schrijver.ShortMono

/-! # Four copies or one missing triangle suffice through degree twelve -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

theorem potential_price {a : ℕ} (he : Even a) (ha : a ≤ 12) : potential a = price a := by
  simp [potential,price,bar,ha,Profile.h_val he]

theorem potential_order (hd : 6 ≤ d) (he : Even d) :
    potential d < potential (d-2) := by
  have h0 : (6:ℝ) ≤ d := by exact_mod_cast hd
  have h1 := log_le_log (by norm_num : (0:ℝ)<6) h0
  rw [show (6:ℝ) = 2*3 by norm_num,log_mul (by norm_num) (by norm_num)] at h1
  have h2 := LogBounds.lower (by norm_num : (1:ℝ) ≤ 3)
  have h3 : 0 < log d - 153/100 := by linarith only [h1,h2,log_two_gt_d9]
  exact sub_pos.mp (pos_of_mul_pos_right
    (h3.trans (tests (by omega) he).potential_gap) (by positivity))

theorem TwinSet.short (h : TwinSet G S B W d) (he : EvenDegrees G) (hp : Above G p)
    (hd : 6 ≤ d) (hu : d ≤ 12) (hl : 4 ≤ B.card) (hk : 4 ≤ W.card) :
    Descends G p S := by
  have hd' := h.toBlock.even he
  have h0 := ((tests (by omega : 4 ≤ d) hd').nonneg (by omega)).1
  have h1 (i) (hi : i ∈ W) : (alpha d + 1/500)/4 < Q d 4 (deg G i) := by
    obtain ⟨_,ha,hb⟩ := h.capacities he hi
    exact four_term hd hu hd' (hl.trans ha) hb (he i)
  have hh := sum_lt_sum_of_nonempty (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) hk)) h1
  rw [sum_const,nsmul_eq_mul] at hh
  have hx := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ W.card by exact_mod_cast hk)
    (show 0 ≤ (alpha d+1/500)/4 by positivity)
  exact h.remove he hp (by decide : 1 ≤ 4) hl (by linarith only [hx,hh])

theorem Residual.high (h : Residual G price S B d) (he : EvenDegrees G)
    (hp : Above G price) (hc : G.Preconnected) : 14 ≤ d := by
  have hd := h.pos
  have hd' := h.toBlock.even he
  by_contra! ht
  have hu : d ≤ 12 := by obtain ⟨k,hk⟩ := hd'; omega
  obtain ⟨W,hw⟩ := h.twins he hp
  have hl : 4 ≤ B.card := by have := h.dense; omega
  apply h.irreducible
  by_cases hk : 4 ≤ W.card
  · exact hw.short he hp hd hu hl hk
  have hk' : W.card = 3 := by have := hw.size_bound; omega
  have h4 : 4 ≤ d := by omega
  have ho : price d ≤ price (d-2) := by
    rw [← potential_price hd' hu,← potential_price (prev_even h4 hd').2 (by omega)]
    exact (potential_order hd hd').le
  have h0 := hw.tri_gain he hc hk' h4 ho
  have hs := (hw.missing he hc hk').1
  have hn := card_pos.mpr (h.members.mono h.toBlock.sub)
  have hz : slack G price ∅ < slack G price S := by
    rw [hs,show slack G price ∅ = 0 by simp [slack,budget,F_empty he]]
    exact h0
  exact ⟨∅,by simpa using hn,hz.le,fun _ => hz⟩

end Schrijver.Loop

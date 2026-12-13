import Schrijver.SlicePeak

/-! # Interpolating the lengths of normalized superlevel sets -/
noncomputable section
namespace Schrijver.Marginal
open Real Finset
open scoped Classical

open MeasureTheory
open scoped ENNReal
open Schrijver.Circular

variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}

def Between (a b : ℝ) (f g h : ℝ → ℝ) :=
  ∀ x y, MixBound a b (f x) (g y) (h (a*x+b*y))

theorem scaled_bound (ha : 0 < a) (hb : 0 < b) (he : a+b = 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hz : log C = a*log A + b*log B)
    (ht : 0 < t) (hx : t*A ≤ x) (hy : t*B ≤ y)
    {z : ℝ} (h : MixBound a b x y z) : t*C ≤ z := by
  have hl := mul_pos ht hA
  have hr := mul_pos ht hB
  obtain ⟨hp,hq⟩ := h (hl.trans_le hx) (hr.trans_le hy)
  rw [← log_le_log_iff (mul_pos ht hC) hp,log_mul ht.ne' hC.ne',hz]
  have hh := add_le_add (mul_le_mul_of_nonneg_left (log_le_log hl hx) ha.le)
    (mul_le_mul_of_nonneg_left (log_le_log hr hy) hb.le)
  rw [log_mul ht.ne' hA.ne',log_mul ht.ne' hB.ne'] at hh
  linarith only [hh,hq,congrArg (fun u : ℝ => u*log t) he]

theorem level_ineq (hf : Test f) (hg : Test g) (hh : Test h) (hs : Slice h)
    (ha : 0 < a) (hb : 0 < b) (he : a+b = 1)
    (hA : 0 < peak f) (hB : 0 < peak g) (hC : 0 < C)
    (hz : log C = a*log (peak f) + b*log (peak g))
    (hi : Between a b f g h) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    a*amount (lowerCap f (peak f)) t + b*amount (lowerCap g (peak g)) t ≤
      amount (lowerCap h C) t := by
  rw [volume_amount (hf.cap hA).meas,volume_amount (hg.cap hB).meas,
    volume_amount (hh.cap hC).meas,← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ pi_pos.le
  refine level_length Set.inter_subset_right Set.inter_subset_right Set.inter_subset_right
    (level_exists hA ht.2) (level_exists hB ht.2) ha hb ?_ ?_
  · rw [cap_set hC ht.2.le]
    exact level_convex hs (mul_pos ht.1 hC)
  rw [cap_set hA ht.2.le,cap_set hB ht.2.le,cap_set hC ht.2.le]
  intro x hx y hy
  exact ⟨scaled_bound ha hb he hA hB hC hz ht.1 hx.1 hy.1 (hi _ _),
    blend_mem hx.2 hy.2 ha.le hb.le he⟩

theorem normalized_area (hf : Test f) (hg : Test g) (hh : Test h) (hs : Slice h)
    (ha : 0 < a) (hb : 0 < b) (he : a+b = 1)
    (hA : 0 < peak f) (hB : 0 < peak g) (hC : 0 < C)
    (hz : log C = a*log (peak f) + b*log (peak g))
    (hi : Between a b f g h) :
    a*((∫ x, f x ∂uniform)/peak f) + b*((∫ x, g x ∂uniform)/peak g) ≤
      (∫ x, h x ∂uniform)/C := by
  refine le_trans ?_ (hh.cap_area hC)
  rw [← hf.peak_area hA,← hg.peak_area hB,
    (hf.cap hA).layers (fun _ _ => min_le_right _ _),
    (hg.cap hB).layers (fun _ _ => min_le_right _ _),
    (hh.cap hC).layers (fun _ _ => min_le_right _ _),
    ← integral_const_mul,← integral_const_mul,
    ← integral_add ((amount_int _).const_mul _) ((amount_int _).const_mul _)]
  apply integral_mono_ae (((amount_int _).const_mul _).add ((amount_int _).const_mul _))
    (amount_int _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact level_ineq hf hg hh hs ha hb he hA hB hC hz hi ht

end Schrijver.Marginal

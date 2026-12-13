import Schrijver.SliceArea

/-! # A one-dimensional marginal inequality by superlevel lengths -/
noncomputable section
namespace Schrijver.Marginal
open Real Finset
open scoped Classical

open MeasureTheory
open scoped ENNReal
open Schrijver.Circular

variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}

theorem log_average (ha : 0 < a) (hb : 0 < b) (he : a+b = 1) (hx : 0 < x)
    (hy : 0 < y) (hs : a*x+b*y ≤ t) : a * log x + b * log y ≤ log t := by
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hs
  have hu (z : ℝ) (hz : 0 < z) : (log z-log t)*t ≤ z-t := by
    have hr := log_le_sub_one_of_pos (div_pos hz ht)
    rw [log_div hz.ne' ht.ne',div_sub_one ht.ne'] at hr
    exact (le_div_iff₀ ht).mp hr
  apply le_of_mul_le_mul_right _ ht
  linarith only [mul_le_mul_of_nonneg_left (hu x hx) ha.le,
    mul_le_mul_of_nonneg_left (hu y hy) hb.le,hs,congrArg (· * t) he,
    congrArg (· * (log t*t)) he]

theorem one_coordinate (hf : Test f) (hg : Test g) (hh : Test h) (hs : Slice h)
    (ha : 0 < a) (hb : 0 < b) (he : a+b = 1) (hi : Between a b f g h) :
    MixBound a b (∫ x, f x ∂uniform) (∫ x, g x ∂uniform) (∫ x, h x ∂uniform) := by
  intro hx hy
  have hA := hf.peak_pos hx
  have hB := hg.peak_pos hy
  let C := exp (a*log (peak f)+b*log (peak g))
  have hC : 0 < C := exp_pos _
  have hz : log C = a*log (peak f)+b*log (peak g) := log_exp _
  have hw := normalized_area hf hg hh hs ha hb he hA hB hC hz hi
  have h1 := div_pos hx hA
  have h2 := div_pos hy hB
  have hp : 0 < ∫ x, h x ∂uniform :=
    by simpa only [zero_mul] using (lt_div_iff₀ hC).mp ((show 0 < a*((∫ x, f x ∂uniform)/peak f) + b*((∫ x, g x ∂uniform)/peak g) by positivity).trans_le hw)
  have hl := log_average ha hb he h1 h2 hw
  rw [log_div hx.ne' hA.ne',log_div hy.ne' hB.ne',log_div hp.ne' hC.ne',hz] at hl
  exact ⟨hp,by linarith only [hl]⟩

end Schrijver.Marginal

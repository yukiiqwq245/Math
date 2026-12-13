import Schrijver.GroupTerms
import Mathlib.MeasureTheory.Integral.Pi

/-! # Normalized integration over one half-period -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

def interval := Set.Ioo (-(π/2)) (π/2)
def uniform : Measure ℝ := (ENNReal.ofReal π)⁻¹ • volume.restrict interval

instance : IsProbabilityMeasure uniform := by
  refine ⟨?_⟩
  rw [uniform,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    interval,Real.volume_Ioo,show π/2 - -(π/2) = π by ring]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr pi_pos) ENNReal.ofReal_ne_top

theorem integral_uniform (f : ℝ → ℝ) :
    ∫ x, f x ∂uniform = (∫ x in (-(π/2))..(π/2), f x) / π := by
  rw [uniform,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal pi_pos.le,
    smul_eq_mul,interval,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le (by linarith [pi_pos] : -(π/2) ≤ π/2),div_eq_inv_mul _ π]

theorem shift_uniform (f : ℝ → ℝ) :
    ∫ x, f x ∂uniform = Angle.mean (fun x => f (x-π/2)) := by
  rw [integral_uniform,Angle.mean,intervalIntegral.integral_comp_sub_right,
    zero_sub,show π-π/2 = π/2 by ring]

theorem neg_uniform (f : ℝ → ℝ) :
    ∫ x, f (-x) ∂uniform = ∫ x, f x ∂uniform := by
  rw [integral_uniform,integral_uniform,intervalIntegral.integral_comp_neg,neg_neg]

theorem cos_pow (d : ℕ) : ∫ x, cos x ^ d ∂uniform = Angle.H d := by
  rw [shift_uniform,Angle.H]
  simp only [Real.cos_sub_pi_div_two]

theorem cos_sin (a j : ℕ) :
    ∫ x, cos x ^ a * sin x ^ (2*j) ∂uniform = Angle.mixed a j := by
  rw [shift_uniform,Angle.mixed]
  simp only [Real.cos_sub_pi_div_two,Real.sin_sub_pi_div_two,Even.neg_pow (even_two_mul j)]

theorem angles_weight {d k : ℕ} (he : Even d) (hk : k ≤ d) :
    (∫ x, cos x ^ (d-k) * sin x ^ k ∂uniform) = Angle.H d * mu d k := by
  by_cases h : Even k
  · obtain ⟨j,rfl⟩ := h
    rw [← two_mul,cos_sin]
    exact (mu_angular he (by omega)).symm
  · have hz : count k = 0 := Nat.eq_zero_of_not_pos (mt count_pos.mp h)
    have ho : Odd k := Nat.not_even_iff_odd.mp h
    have hv := neg_uniform (fun x => cos x ^ (d-k) * sin x ^ k)
    simp only [cos_neg,sin_neg,ho.neg_pow,mul_neg,integral_neg] at hv
    rw [mu,hz,Nat.cast_zero,zero_mul,zero_div,mul_zero]
    linarith only [hv]

end Schrijver.Circular

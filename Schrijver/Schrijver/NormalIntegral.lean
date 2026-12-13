import Schrijver.CosineFlow

/-! # A positive boundary term on the truncated Gaussian interval -/
noncomputable section
namespace Schrijver.Marginal
open Real Finset
open scoped Classical

open MeasureTheory
open scoped ENNReal
open Schrijver.Circular

variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}

variable {r : ℝ}

theorem space_nonnegative (hr : 0 < r) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ ∫ x in (-(π/2))..(π/2), derivKernel r t x := by
  have hc : Continuous (derivKernel r t) := by unfold derivKernel oscill; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => space_deriv hr t x)
    (hc.intervalIntegrable _ _),mul_neg,sin_neg]
  have h := sin_nonneg_of_nonneg_of_le_pi (x:=t*(π/2))
    (mul_nonneg ht.1 (by positivity)) (by nlinarith [ht.2,pi_pos])
  unfold oscill
  apply sub_nonneg.mpr
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr h))
    (by positivity)

theorem normal_integral (hr : 0 < r) :
    0 ≤ ∫ x, normal r x * (cos x - exp (-r/2)) ∂uniform := by
  have hc : Continuous (Function.uncurry (derivKernel r)) := by
    unfold Function.uncurry derivKernel oscill
    fun_prop
  have hf : IntegrableOn (Function.uncurry (derivKernel r))
      (Set.uIoc 0 1 ×ˢ Set.uIoc (-(π/2)) (π/2)) :=
    (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have he := intervalIntegral_intervalIntegral_swap hf
  simp_rw [dual_fundamental] at he
  rw [integral_uniform,← he]
  exact div_nonneg (intervalIntegral.integral_nonneg zero_le_one
    (fun _ ht => space_nonnegative hr ht)) pi_pos.le

theorem normal_integrable (hr : 0 < r) :
    Integrable (fun x => normal r x * (cos x - exp (-r/2))) uniform := by
  apply Integrable.of_bound (by unfold normal; fun_prop) 2
  filter_upwards with x
  have hn : normal r x ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) (sq_nonneg _))
  have ha : |cos x-exp (-r/2)| ≤ 2 := (abs_sub _ _).trans
    (by rw [abs_of_pos (exp_pos _)]; linarith [abs_cos_le_one x,
      exp_le_one_iff.mpr (by linarith : -r/2 ≤ 0)])
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < normal r x from exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hn).trans ha

end Schrijver.Marginal

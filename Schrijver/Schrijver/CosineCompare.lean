import Schrijver.MarginalIntegral
import Schrijver.NormalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Comparison with a truncated Gaussian by one sign change -/
noncomputable section
namespace Schrijver.Marginal
open Real Finset
open scoped Classical

open MeasureTheory
open scoped ENNReal
open Schrijver.Circular

variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}

variable {r : ℝ}

theorem cosine_point (hr : 0 < r) (hs : Slice f) (he : ∀ t, f (-t) = f t)
    (hn : ∀ t, 0 ≤ f t) (hx : x ∈ interval) :
    f (arccos (exp (-r/2))) * (normal r x * (cos x - exp (-r/2))) ≤
      (normal r x * f x) * (cos x - exp (-r/2)) := by
  let y := arccos (exp (-r/2))
  have hp : 0 < exp (-r/2) := exp_pos _
  have hu : exp (-r/2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hc : cos y = exp (-r/2) := cos_arccos (by linarith) hu
  have hy : 0 ≤ y := arccos_nonneg _
  have hf : f |x| = f x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,he]
  have hl := slice_anti hs he hn
  have ht : 0 < normal r x := exp_pos _
  have hq : |x| ≤ π := by linarith [(abs_lt.mpr hx : |x| < π/2),pi_pos]
  have hm : 0 ≤ (f x - f y)*(cos x - exp (-r/2)) := by
    rcases le_total |x| y with h|h
    · have ha := hl (abs_nonneg x) hy h
      rw [hf] at ha
      have hb := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (arccos_le_pi _) h
      rw [hc,cos_abs] at hb
      exact mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    · have ha := hl hy (abs_nonneg x) h
      rw [hf] at ha
      have hb := cos_le_cos_of_nonneg_of_le_pi hy hq h
      rw [hc,cos_abs] at hb
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha) (sub_nonpos.mpr hb)
  change f y * _ ≤ _
  linarith only [mul_nonneg ht.le hm]

theorem cosine_compare (hr : 0 < r) (hs : Slice f) (he : ∀ t, f (-t) = f t)
    (hn : ∀ t, 0 ≤ f t) (hg : Integrable g uniform)
    (hgf : ∀ x, g x = normal r x * f x)
    (hk : Integrable (fun x => g x * cos x) uniform) :
    exp (-r/2) * (∫ t, g t ∂uniform) ≤ ∫ t, g t * cos t ∂uniform := by
  apply sub_nonneg.mp
  rw [mul_comm,← integral_mul_const,← integral_sub hk (hg.mul_const _)]
  have hh := integral_mono_ae ((normal_integrable hr).const_mul (f (arccos (exp (-r/2)))))
    (hk.sub (hg.mul_const (exp (-r/2)))) (by
      filter_upwards [ae_uniform] with x hx
      simp only [Pi.sub_apply,← mul_sub,hgf x]
      exact cosine_point hr hs he hn hx)
  rw [integral_const_mul] at hh
  exact (mul_nonneg (hn _) (normal_integral hr)).trans hh

end Schrijver.Marginal

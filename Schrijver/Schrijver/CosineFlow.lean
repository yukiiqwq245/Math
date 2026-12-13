import Schrijver.LevelLength

/-! # A differential identity for the truncated Gaussian cosine expectation -/
noncomputable section
namespace Schrijver.Marginal
open Real Finset
open scoped Classical

open MeasureTheory
open scoped ENNReal
open Schrijver.Circular

variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}

variable {r : ℝ}

def normal (r x : ℝ) := exp (-(1/(2*r))*x^2)
def oscill (r t x : ℝ) := exp (r/2*(t^2-1) - (1/(2*r))*x^2)
def derivKernel (r t x : ℝ) := oscill r t x * (r*t*cos (t*x) - x*sin (t*x))

theorem dual_deriv (r t x : ℝ) :
    HasDerivAt (fun u => oscill r u x * cos (u*x)) (derivKernel r t x) t := by
  have z := hasDerivAt_id' t
  have he := (((((z.pow 2).sub_const 1).const_mul (r/2)).sub_const
    (1/(2*r)*x^2)).exp).mul (z.mul_const x).cos
  unfold derivKernel oscill
  convert! he using 1
  norm_num
  ring

theorem space_deriv (hr : 0 < r) (t x : ℝ) :
    HasDerivAt (fun y => r * oscill r t y * sin (t*y)) (derivKernel r t x) x := by
  have z := hasDerivAt_id' x
  have he := (((((z.pow 2).const_mul (1/(2*r))).const_sub
    (r/2*(t^2-1))).exp).const_mul r).mul (z.const_mul t).sin
  unfold derivKernel oscill
  convert! he using 1
  norm_num
  field_simp
  ring

theorem dual_fundamental (r x : ℝ) :
    (∫ t in (0:ℝ)..1, derivKernel r t x) = normal r x * (cos x - exp (-r/2)) := by
  have hc : Continuous (fun t => derivKernel r t x) := by unfold derivKernel oscill; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dual_deriv r t x)
    (hc.intervalIntegrable _ _)]
  simp only [oscill,normal,one_mul,zero_mul,cos_zero,mul_one,one_pow,sub_self,mul_zero,
    zero_sub,zero_pow (by decide : (2:ℕ) ≠ 0),← neg_mul]
  rw [show r/2 * -1 - 1/(2*r)*x^2 = -(1/(2*r))*x^2 + -r/2 by ring,exp_add]
  ring

end Schrijver.Marginal

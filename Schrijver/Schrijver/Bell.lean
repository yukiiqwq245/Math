import Schrijver.BoxLower
import Schrijver.Region
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # One dimensional Gaussian normalization on the half-angle scale -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a c : ℝ}

def bell (a x : ℝ) := exp (-a*x^2)
def width (a : ℝ) := √(π/a)/π

theorem width_pos (ha : 0 < a) : 0 < width a := by unfold width; positivity

theorem width_log (ha : 0 < a) : log (width a) = -(log π + log a)/2 := by
  rw [width,log_div (by positivity) pi_pos.ne',log_sqrt (by positivity),
    log_div pi_pos.ne' ha.ne']
  ring

theorem bell_integral (a : ℝ) : (∫ x, bell a x ∂line) = width a := by
  unfold bell width
  rw [line_integral,integral_gaussian]

theorem tensor_bell (S : Finset V) (a : ℝ) :
    (∫ x, exp (-a * (∑ i ∈ S, x i^2)) ∂region S) = width a ^ S.card := by
  have h (x : V → ℝ) : exp (-a * (∑ i ∈ S, x i^2)) = ∏ i ∈ S, bell a (x i) := by
    rw [mul_sum,Real.exp_sum]
    rfl
  simp_rw [h]
  rw [region_tensor S (fun _ => bell a)]
  simp only [bell_integral,prod_const]

theorem tensor_integrable (S : Finset V) (ha : 0 < a) :
    Integrable (fun x => exp (-a * (∑ i ∈ S, x i^2))) (region S) := by
  let f := fun i (t : ℝ) => if i ∈ S then bell a t else 1
  have hi (i : V) : Integrable (f i) (side S i) := by
    by_cases h : i ∈ S
    · simp only [f,side,if_pos h]
      exact (integrable_exp_neg_mul_sq ha).smul_measure
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr pi_pos))
    · simp only [f,side,if_neg h]
      exact integrable_const _
  have h (x : V → ℝ) : exp (-a * (∑ i ∈ S, x i^2)) = ∏ i, f i (x i) := by
    simp only [f,← prod_filter,filter_mem_eq_inter,univ_inter,mul_sum,exp_sum,bell]
  simp_rw [h]
  exact Integrable.fintype_prod hi

theorem bell_shift (a y : ℝ) {n : ℝ} (hn : 0 < n) :
    (∫ t, exp (-a*(y+n*t)^2) ∂line) = width a / n := by
  rw [line_integral,Measure.integral_comp_mul_left (fun t => exp (-a*(y+t)^2)) n,
    abs_of_pos (inv_pos.mpr hn),smul_eq_mul,
    moved_integral (measurePreserving_add_left (volume : Measure ℝ) y)
      (g:=fun t => exp (-a*t^2)) (by fun_prop),integral_gaussian,width]
  ring

end Schrijver.Circular

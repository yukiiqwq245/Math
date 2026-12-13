import Schrijver.Angles
import Schrijver.PairBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # The mixed term in the two-neighbour moment, equation (11) -/
noncomputable section
namespace Schrijver.Angle
open Real MeasureTheory

def rad (x t : ℝ) := √(sin t^2+x*cos t^2)
def blend (s t : ℝ) := s*sin t+(1-s)*rad (1/2) t
def arc (x : ℝ) := x*√(1-x^2)+arcsin x

theorem rad_cont (x : ℝ) : Continuous (rad x) := by unfold rad; fun_prop
theorem blend_cont (s : ℝ) : Continuous (blend s) := by
  unfold blend
  have := rad_cont (1/2)
  fun_prop

theorem deriv_arc {x : ℝ} (hx : x^2 < 1) : HasDerivAt arc (2*√(1-x^2)) x := by
  have hp : 0 < 1-x^2 := by linarith
  have hs : 0 < √(1-x^2) := by positivity
  have h1 : x ≠ -1 := by intro h; rw [h] at hx; norm_num at hx
  have h2 : x ≠ 1 := by intro h; rw [h] at hx; norm_num at hx
  have hd := hasDerivAt_id' x
  have hf := (hd.mul ((((hd.pow 2).const_sub 1).sqrt hp.ne'))).add
    (hasDerivAt_arcsin h1 h2)
  unfold arc
  convert! hf using 1
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,one_mul,mul_one]
  field_simp
  nlinarith [sq_sqrt hp.le]

theorem arc_at : arc (1/√2) = 1/2+π/4 := by
  have he : 1/√2 = sin (π/4) := by
    rw [sin_pi_div_four]
    have h2 : 0 < √(2:ℝ) := by positivity
    field_simp
    norm_num
  have hf : 1/√2*√(1-(1/√2)^2) = (1:ℝ)/2 := by
    rw [div_pow,sq_sqrt (by norm_num)]
    norm_num
    rw [← pow_two,inv_pow,sq_sqrt (by norm_num),one_div]
  rw [arc,hf,he,arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]

theorem deriv_cross (t : ℝ) :
    HasDerivAt (fun x => -√2*arc (cos x/√2)) (2*sin t*rad (1/2) t) t := by
  have hs : 0 < √(2:ℝ) := by positivity
  have hb : (cos t/√2)^2 < 1 := by
    rw [div_pow,sq_sqrt (by norm_num)]
    nlinarith [sin_sq_add_cos_sq t, sq_nonneg (sin t)]
  have hf := ((deriv_arc hb).comp t ((hasDerivAt_cos t).div_const (√2))).const_mul (-√2)
  have he : 1-(cos t/√2)^2 = sin t^2+1/2*cos t^2 := by
    rw [div_pow,sq_sqrt (by norm_num)]
    linarith only [sin_sq_add_cos_sq t]
  convert! hf using 1
  rw [he,rad]
  field_simp

theorem cross_moment : mean (fun t => 2*sin t*rad (1/2) t) =
    √2*(1/π+1/2) := by
  have hc : Continuous (fun t => 2*sin t*rad (1/2) t) := by
    have := rad_cont (1/2)
    fun_prop
  have he : arc (-(1/√2)) = -arc (1/√2) := by
    simp only [arc,neg_sq,arcsin_neg]
    ring
  rw [mean,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv_cross t)
    (hc.intervalIntegrable _ _),cos_pi,cos_zero,neg_div,he,arc_at]
  have := pi_pos
  field_simp
  ring

theorem rad_second : mean (fun t => rad (1/2) t^2) = 3/4 := by
  have he : (fun t => rad (1/2) t ^ 2) =
      fun t => (1:ℝ)/2+(1/2)*sin t^2 := by
    funext t
    rw [rad,sq_sqrt (by positivity)]
    linarith only [sin_sq_add_cos_sq t]
  rw [he,mean_add continuous_const (by fun_prop),mean_const,mean_mul]
  change 1/2+(1/2)*H 2 = (3:ℝ)/4
  rw [H_two]
  norm_num

theorem blend_second (s : ℝ) :
    mean (fun t => blend s t ^ 2) = Deletion.mixture s := by
  have he : (fun t => blend s t ^ 2) = fun t =>
      s^2*sin t^2+(1-s)^2*rad (1/2) t^2+(s*(1-s))*(2*sin t*rad (1/2) t) := by
    funext t
    unfold blend
    ring
  have := rad_cont (1/2)
  rw [he,mean_add (by fun_prop) (by fun_prop),mean_add (by fun_prop) (by fun_prop),
    mean_mul,mean_mul,mean_mul,cross_moment,rad_second]
  rw [show mean (fun t => sin t^2) = 1/2 from H_two,Deletion.mixture]
  ring

end Schrijver.Angle

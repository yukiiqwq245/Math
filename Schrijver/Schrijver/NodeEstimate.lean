import Schrijver.Penalties

/-! # A trigonometric lower bound with exactly integrable moments -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

variable {x y u v c w : ℝ}

def anglePoly (x : ℝ) := sin x * cos x *
    (1 + 2/3 * sin x ^ 2 + 8/15 * sin x ^ 4)

theorem deriv_anglePoly (x : ℝ) :
    HasDerivAt anglePoly (1 - 16/5 * sin x ^ 6) x := by
  have s := hasDerivAt_sin x
  have h := (s.mul (hasDerivAt_cos x)).mul
    ((((s.pow 2).const_mul (2/3)).const_add 1).add ((s.pow 4).const_mul (8/15)))
  unfold anglePoly
  convert! h using 1
  norm_num
  linear_combination -(1+2*(sin x)^2+8/3*(sin x)^4) * sin_sq_add_cos_sq x

theorem anglePoly_ge (hx : 0 ≤ x) (hu : x < π/2) :
    x ≤ anglePoly x + tan x * sin x ^ 6 := by
  have h := LogBounds.from_derivative (f:=fun t => anglePoly t + tan t * sin t ^ 6 - t) hx (by
    intro t ht
    have hp := cos_pos_of_mem_Ioo (x:=t) ⟨by linarith [ht.1,pi_pos],ht.2.trans_lt hu⟩
    refine ⟨_,((deriv_anglePoly t).add ((hasDerivAt_tan hp.ne').mul
      ((hasDerivAt_sin t).pow 6))).sub (hasDerivAt_id' t),?_⟩
    norm_num
    rw [tan_eq_sin_div_cos]
    field_simp
    linarith only [sq_nonneg (sin t ^ 3), sq_nonneg (sin t ^ 3 * cos t)])
  have hz : anglePoly 0 = 0 := by simp [anglePoly]
  simp only [hz,tan_zero,zero_mul,zero_add,sub_zero] at h
  linarith

theorem node_side (hl : 0 ≤ c) (hc : c ≤ 1) (hx : 0 ≤ x) (hu : x < π/2) :
    node c (sin x ^ 2) ≤ -2 * log (cos x) - c*x^2 := by
  have h := LogBounds.from_derivative
    (f:=fun t => -2*log (cos t) - c*t^2 - node c (sin t ^ 2)) hx (by
    intro t ht
    have hp := cos_pos_of_mem_Ioo (x:=t) ⟨by linarith [ht.1,pi_pos],ht.2.trans_lt hu⟩
    have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
    have s := (hasDerivAt_sin t).pow 2
    refine ⟨_,((((hasDerivAt_cos t).log hp.ne').const_mul (-2)).sub
      (((hasDerivAt_id' t).pow 2).const_mul c)).sub
      (((s.const_mul (1-c)).add ((s.pow 2).const_mul (1/2-c/3))).add
      ((s.pow 3).const_mul (1/3-8*c/45))),?_⟩
    norm_num
    have h1 := mul_le_mul_of_nonneg_left (anglePoly_ge ht.1 (ht.2.trans_lt hu)) hl
    have h2 := mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg
      (show 0 ≤ tan t by rw [tan_eq_sin_div_cos]; positivity) (pow_nonneg hs 6))
    have h3 : 0 ≤ 2*(c*(anglePoly t + tan t * sin t ^ 6 - t) +
        (1-c)*(tan t * sin t ^ 6)) := by linarith only [h1,h2]
    rw [← sub_nonneg]
    refine h3.trans_eq ?_
    unfold anglePoly
    rw [tan_eq_sin_div_cos]
    field_simp
    ring_nf
    simp only [show cos t ^ 2 = 1 - sin t ^ 2 from cos_sq' t]
    ring)
  simp only [sin_zero,cos_zero,log_one,mul_zero,sub_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,node,add_zero] at h
  unfold node
  linarith

theorem node_log (hl : 0 ≤ c) (hc : c ≤ 1) (hx : x ∈ interval) :
    node c (sin x ^ 2) ≤ -2 * log (cos x) - c*x^2 := by
  rcases le_total 0 x with h|h
  · exact node_side hl hc h hx.2
  · simpa only [sin_neg,neg_sq,cos_neg] using
      node_side hl hc (neg_nonneg.mpr h) (show -x < π/2 by linarith [hx.1])

end Schrijver.Circular

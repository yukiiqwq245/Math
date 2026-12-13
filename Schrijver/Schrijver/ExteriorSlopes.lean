import Schrijver.CompletedBlock

/-! # Uniform slopes in the estimate for the exterior -/
noncomputable section
namespace Schrijver.Exterior
open Real Finset Scalar Loop Network Subdivision
open scoped Classical

variable {d a b l E z x : ℝ}



theorem range16 (hd : 16 ≤ d) :
    277/100 < log d ∧ 377/100-16/d < log d ∧ log d < 278/100+(d-16)/16 := by
  have hp : 0 < d := by linarith
  have he : log (16:ℝ) = 4*log 2 := by
    rw [show (16:ℝ)=2^4 by norm_num,log_pow]
    norm_num
  have h1 := Est.support hp (by norm_num : (0:ℝ) < 16)
  rw [sub_div,div_self hp.ne'] at h1
  exact ⟨by linarith only [log_le_log (by norm_num) hd,he,log_two_gt_d9],
    by linarith only [h1,he,log_two_gt_d9],
    by linarith only [Est.tangent hp (by norm_num : (0:ℝ) < 16),he,log_two_lt_d9]⟩

theorem lower_beta (hd : 16 ≤ d)
    (hb : log d/2+Wallis.C-(3*log d-2)/(2*d) < b) : log d/2+1/40 < b := by
  have h1 : (3*log d-2)/(2*d) ≤ 1/5 := by
    rw [div_le_iff₀ (by linarith : 0 < 2*d)]
    linarith only [hd,(range16 hd).2.2]
  linarith only [Est.C_range.1,h1,hb]

theorem top_log (hd : 16 ≤ d) : log d ≤ 2+d/20 := by
  have hp : 0 < d := by linarith
  linarith only [Est.tangent hp (by norm_num : (0:ℝ) < 20),Est.twenty.2]

theorem upper_beta (hd : 16 ≤ d)
    (hb : d*b < log d/2+Wallis.C) : b < 21/200 := by
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ d)
  linarith only [Est.C_range.2,hb,top_log hd,hd]

/-- The linear comparisons in (25) require only the supporting
line for log centred at 16, written as a lower bound in 1/d. -/
theorem slopes (hd : 16 ≤ d) (ha : 1/4 < log d/2-a)
    (hb : log d/2+1/40 < b) :
    69/40 < b*(1+6/d) ∧ 39/20 < (2*b-a)*(1+6/d) ∧
      69/20 < (2*b-a+2/3*(log d-153/100))*(1+6/d) := by
  have hp : 0 < d := by linarith
  have h1 := (range16 hd).1
  have h2 := (range16 hd).2.1
  rw [show (16:ℝ)/d=8/3*(6/d) by ring] at h2
  have h3 : 6/d ≤ 3/8 := (div_le_iff₀ hp).mpr (by linarith)
  have h4 := mul_le_mul_of_nonneg_right ha.le (div_nonneg (show (0:ℝ) ≤ 6 by norm_num) hp.le)
  have h5 := mul_le_mul_of_nonneg_right hb.le (div_nonneg (show (0:ℝ) ≤ 6 by norm_num) hp.le)
  have h6 := mul_le_mul_of_nonneg_right h1.le (div_nonneg (show (0:ℝ) ≤ 6 by norm_num) hp.le)
  have h7 : 0 ≤ 6/d := by positivity
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [ha,hb,h1,h2,h3,h4,h5,h6,h7]

theorem endpoints (hd : 16 ≤ d) (ha : 1/4 < log d/2-a)
    (hb : log d/2+1/40 < b) (hz : 2 ≤ z) (hx : 0 ≤ x) (hu : x ≤ 2/3) :
    a-(log d-153/100)*x+z*(39/40+9*x/8)/(1+6/d) < z*b := by
  have hp : 0 < d := by linarith
  have h0 : 0 < 1+6/d := by positivity
  obtain ⟨h1,h2,h3⟩ := slopes hd ha hb
  have h4 : 39/40+9*x/8 < b*(1+6/d) := by linarith only [hu,h1]
  have h5 : 2*(39/40+9*x/8) < (2*b-a+(log d-153/100)*x)*(1+6/d) := by
    have hq : 0 < 1-3*x/2 ∨ 0 < 3*x/2 := by
      by_cases hh : 0 < x
      · right; linarith
      · left; linarith
    have he : 0 ≤ 1-3*x/2 := by linarith
    have hf : 0 ≤ 3*x/2 := by positivity
    rcases hq with hy|hy
    · linarith only [mul_lt_mul_of_pos_right h2 hy,mul_le_mul_of_nonneg_right h3.le hf]
    · linarith only [mul_le_mul_of_nonneg_right h2.le he,mul_lt_mul_of_pos_right h3 hy]
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ h0]
  linarith only [h5,mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr h4.le)]

end Schrijver.Exterior

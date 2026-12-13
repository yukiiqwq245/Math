import Schrijver.SimplePhi

/-! # A single real cutoff for all degrees at least twenty -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar

variable {d x k v R : ℝ}

theorem log_anchor (hd : 20 ≤ d) :
    299/100 < log d ∧ 399/100-20/d < log d := by
  have h := (Est.range20 hd).1
  have hp : 0 < d := by linarith
  rw [sub_div,div_self hp.ne'] at h
  exact ⟨Profile.D_lower hd,by linarith only [h]⟩

theorem cc_bounds (hd : 20 ≤ d) :
    0 < cc d ∧ d*cc d < 1 ∧ 7/24*(1+3/d) ≤ cc d*(7*(d-2)/12) := by
  have h0 : 0 < d := by linarith
  have hp : 0 < d-1 := by linarith
  have hq : 0 < d-3 := by linarith
  have hm := sub_nonneg.mpr hd
  rw [cc]
  refine ⟨by positivity,?_,?_⟩
  · field_simp
    linarith only [pow_nonneg hm 3,sq_nonneg (d-20),hd]
  · field_simp
    linarith only [sq_nonneg (d-20),hd]

theorem line_min (hd : 20 ≤ d) :
    log d-5/4+7/(8*d) < linePhi d ((d+1)/3) := by
  rw [linePhi, show 7*(d+1-(d+1)/3)/8-7/4 = 7*(d-2)/12 by ring]
  have h := (cc_bounds hd).2.2
  rw [show 7/24*(1+3/d) = 7/24+7/(8*d) by ring] at h
  linarith only [h]

theorem line_sufficient (hd : 20 ≤ d) :
    d*(log d/2-1/4) < 2*((d+1)/3)*linePhi d ((d+1)/3) := by
  have hp : 0 < d := by linarith
  apply lt_trans _ (mul_lt_mul_of_pos_left (line_min hd) (by positivity : 0 < 2*((d+1)/3)))
  have hl := (log_anchor hd).2
  have hu := (div_lt_iff₀ hp).mp (show (399/100*d-20)/d < log d by
    rw [sub_div,mul_div_cancel_right₀ _ hp.ne']; exact hl)
  field_simp
  linarith only [mul_lt_mul_of_pos_left hu (by positivity : 0 < d+4),sq_nonneg (d-20),hd]

end Schrijver.Loop

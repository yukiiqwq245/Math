import Schrijver.PhiLower

/-! # Moving the cutoff without a floor function -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar
variable {d v k R : ℝ}

theorem line_pos (hd : 20 ≤ d) (hk : 3*k ≤ 2*d) : 0 < linePhi d k := by
  have hx := (log_anchor hd).1
  have hp := (cc_bounds hd).1
  rw [linePhi]
  exact add_pos (by linarith) (mul_pos hp (by linarith))

theorem line_mul (hd : 20 ≤ d) (hk : 3*k ≤ 2*d)
    (hv : v = (d+1)/3) (hr : 2*v ≤ R) (hk' : 2*k ≤ R) :
    2*v*linePhi d v ≤ R*linePhi d k := by
  have hp := (cc_bounds hd).1
  have hn : 0 < v := by linarith
  rcases le_total k v with hl|hl
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (line_pos hd hk).le)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold linePhi
    gcongr
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hk' (line_pos hd hk).le)
    have ha : 0 < log d-153/100+cc d*(7*(d+1-k-v)/8-7/4) := by
      have hh : -d ≤ 7*(d+1-k-v)/8-7/4 := by linarith
      linarith only [(log_anchor hd).1,(cc_bounds hd).2.1,mul_le_mul_of_nonneg_left hh hp.le]
    rw [linePhi,linePhi]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) ha.le]

theorem large_R (hd : 20 ≤ d) (hk : 3*k ≤ 2*d)
    (hr : 2*(d+1) ≤ 3*R) (hk' : 2*k ≤ R) :
    d*(log d/2-1/4) < R*linePhi d k :=
  (line_sufficient hd).trans_le (line_mul hd hk rfl (by linarith) hk')

end Schrijver.Loop

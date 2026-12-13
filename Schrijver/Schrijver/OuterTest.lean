import Schrijver.PhiLower

/-! # Combining two deletions with a single unit charge -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar
variable {d A B u e t : ℝ}

theorem final_two (hd : 20 ≤ d) (ha : 1/4 < log d/2-A)
    (hb : log d/2+1/20 < B) (hu : 3/2*A < d*u) :
    0 < 3*B-A-4+5*u+2*((log d-153/100)/d) := by
  have hp : 0 < d := by linarith
  have h1 := (log_anchor hd).1
  have h2 := (log_anchor hd).2
  have hh : 399/100*d-20 < log d*d := by
    have ht := mul_lt_mul_of_pos_right h2 hp
    rwa [sub_mul,div_mul_cancel₀ _ hp.ne'] at ht
  have hx := mul_lt_mul_of_pos_right hb hp
  have hy := mul_lt_mul_of_pos_right ha (show 0 < d-15/2 by linarith)
  field_simp
  linarith only [hh,hx,hy,hu,hd,h1]

theorem outer_test (hd : 20 ≤ d) (ha : 1/4 < log d/2-A)
    (hb : log d/2+1/20 < B) (hu : 3/2*A < d*u) (h0 : 0 ≤ u)
    (he : 2 ≤ e) (ht : 2*e+1 ≤ t) :
    0 < -A+e*(1/2+(log d-153/100)/d-B)+t*(B+u-1) := by
  have hp : 0 < d := by linarith
  have h1 := (log_anchor hd).1
  have hh : 0 < B+u-1 := by linarith
  have hx : 0 < B-3/2+2*u+(log d-153/100)/d := by
    have : 0 < (log d-153/100)/d := div_pos (by linarith) hp
    linarith
  linarith only [final_two hd ha hb hu,mul_le_mul_of_nonneg_right he hx.le,
    mul_le_mul_of_nonneg_right ht hh.le]

theorem scalar_outer {d : ℕ} (hd : 20 ≤ d) (he : Even d)
    (he' : 2 ≤ e) (ht : 2*e+1 ≤ t) :
    0 < -(d:ℝ)*alpha d + e*(1/2+(log d-153/100)/d-d*beta d)
      + t*(d*beta d+d*gap d-1) := by
  have hh := Profile.bounds (by omega : 16 ≤ d) he
  have hd' : (20:ℝ) ≤ d := by exact_mod_cast hd
  have hb := (Profile.separated_B hd' hh.AV hh.lower).1
  rw [neg_mul]
  exact outer_test hd' hh.AV hb (by
    rw [← mul_assoc (d:ℝ) (d:ℝ),← pow_two]
    exact (tests (by omega : 4 ≤ d) he).diff)
    (mul_nonneg (by positivity) ((tests (by omega : 4 ≤ d) he).nonneg (by omega)).2.le)
    he' ht

end Schrijver.Loop

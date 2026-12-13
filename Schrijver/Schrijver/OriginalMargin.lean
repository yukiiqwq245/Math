import Schrijver.OriginalOuter

/-! # The original pair estimate including d = 18, with a uniform margin -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Wallis
variable {d A B u e t : ℝ}

theorem beta_original (hd : 18 ≤ d)
    (hb : log d/2+C-(3*log d-2)/(2*d) < B) : log d/2+3/100 < B := by
  have h : (3*log d-2)/(2*d) < 39/200 := by
    rw [div_lt_iff₀ (by linarith : 0 < 2*d)]
    linarith only [(Est.range18 hd).2,hd]
  linarith only [h,Est.C_range.1,hb]

theorem original_margin (hd : 18 ≤ d) (ha : 1/4 < log d/2-A)
    (hb : log d/2+3/100 < B) (hu : 3/2*A < d*u) :
    1/20 < 3*B-A-19/5+5*u+2*((log d-153/100)/d) := by
  have hp : 0 < d := by linarith
  have h1 := (Est.range18 hd).1
  have h2 : 389/100*d-18 < log d*d := by
    have ht := (div_le_iff₀ hp).mp (Est.support hp (by norm_num : (0:ℝ) < 18))
    linarith only [ht,mul_lt_mul_of_pos_right Est.eighteen.1 hp]
  have hx := mul_lt_mul_of_pos_right hb hp
  have hy := mul_lt_mul_of_pos_right ha (show 0 < d-15/2 by linarith)
  field_simp
  linarith only [h1,h2,hx,hy,hu,hd]

theorem original_pair (hd : 18 ≤ d) (ha : 1/4 < log d/2-A)
    (hb : log d/2+3/100 < B) (hu : 3/2*A < d*u) (h0 : 0 ≤ u)
    (he : 2 ≤ e) (ht : 2*e+1 ≤ t) :
    1/20 < -A+e*(1/2+(log d-153/100)/d-B)+t*(B+u-96/100) := by
  have hp : 0 < d := by linarith
  have h1 := (Est.range18 hd).1
  have hh : 0 < B+u-96/100 := by linarith
  have hx : 0 < B-142/100+2*u+(log d-153/100)/d := by
    have : 0 < (log d-153/100)/d := div_pos (by linarith) hp
    linarith
  linarith only [original_margin hd ha hb hu,mul_le_mul_of_nonneg_right he hx.le,
    mul_le_mul_of_nonneg_right ht hh.le]

theorem scalar_original {d : ℕ} (hd : 18 ≤ d) (he : Even d)
    (he' : 2 ≤ e) (ht : 2*e+1 ≤ t) :
    1/20 < -(d:ℝ)*alpha d + e*(1/2+(log d-153/100)/d-d*beta d)
      + t*(d*beta d+d*gap d-96/100) := by
  have hh := Profile.bounds (by omega : 16 ≤ d) he
  have hd' : (18:ℝ) ≤ d := by exact_mod_cast hd
  have hb := beta_original hd' hh.lower
  rw [neg_mul]
  exact original_pair hd' hh.AV hb (by
    rw [← mul_assoc (d:ℝ) (d:ℝ),← pow_two]
    exact (tests (by omega : 4 ≤ d) he).diff)
    (mul_nonneg (by positivity) ((tests (by omega : 4 ≤ d) he).nonneg (by omega)).2.le)
    he' ht

end Schrijver.Loop

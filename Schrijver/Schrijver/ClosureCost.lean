import Schrijver.ExteriorCeiling

/-! # A single chord for all numbers of open groups -/
noncomputable section
namespace Schrijver.Exterior
open Real Finset Scalar Loop Network Subdivision
open scoped Classical

variable {x t : ℝ}

theorem chord (ht : 0 ≤ t) (hu : t ≤ 1) (x : ℝ) :
    exp (t*x) ≤ 1-t+t*exp x := by
  have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (0-t*x))
    (show 0 ≤ (1-t)*exp (t*x) by have : 0 ≤ 1-t := sub_nonneg.mpr hu; positivity)
  have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (x-t*x))
    (show 0 ≤ t*exp (t*x) by positivity)
  rw [mul_assoc (1-t) _ (exp _),← exp_add,show t*x+(0-t*x)=0 by ring,exp_zero] at h1
  rw [mul_assoc t _ (exp _),← exp_add,show t*x+(x-t*x)=x by ring] at h2
  linarith only [h1,h2]

theorem linear_exp (ht : 0 ≤ t) (hu : t ≤ 1/2) : exp t ≤ 1+13/10*t := by
  have hl := Bound.lt_log (by decide +kernel : (1:ℚ)/2 < (Box.automatic (33/20)).lo)
  push_cast at hl
  have hh := (exp_lt_exp.mpr hl).trans_eq (exp_log (by norm_num : (0:ℝ) < 33/20))
  have hx := chord (by positivity : 0 ≤ 2*t) (by linarith) (1/2)
  rw [show 2*t*(1/2:ℝ) = t by ring] at hx
  linarith only [hx,mul_le_mul_of_nonneg_left hh.le ht]

def decay : ℝ := 17/24

theorem dec_pos : 0 < decay := by norm_num [decay]
theorem dec_le : decay ≤ 1 := by norm_num [decay]
theorem dec_sq : 1/2 ≤ decay^2 := by norm_num [decay]

theorem dec_five :
    exp (21/40) + exp (21/40+5*log decay) < 2 := by
  have hh := Bound.lt_log (by decide +kernel : (21:ℚ)/40 < (Box.automatic (100/59)).lo)
  push_cast at hh
  have hu := (exp_lt_exp.mpr hh).trans_eq (exp_log (by norm_num : (0:ℝ) < 100/59))
  rw [exp_add,show (5:ℝ) = (5:ℕ) by norm_num,exp_nat_mul,exp_log dec_pos]
  norm_num [decay]
  linarith only [hu]

theorem dec_segment (ht : 0 ≤ t) (hu : t ≤ 5) :
    exp (21/200*t)+exp (21/200*t+t*log decay) ≤ 2 := by
  have h0 : 0 ≤ t/5 := by positivity
  have h5 : t/5 ≤ 1 := by linarith
  have h1 := chord h0 h5 (21/40)
  have h2 := chord h0 h5 (21/40+5*log decay)
  rw [show t/5*(21/40)=21/200*t by ring] at h1
  rw [show t/5*(21/40+5*log decay)=21/200*t+t*log decay by ring] at h2
  linarith only [h1,h2,mul_le_mul_of_nonneg_left dec_five.le h0]

theorem dec_final (o : ℕ) (h1 : x < 21/200*(o:ℝ)) (h2 : x < 21/40) :
    (1+decay^o)/2*exp x < 1 := by
  let t := min (o:ℝ) 5
  have ht : 0 ≤ t := by unfold t; positivity
  have hq : t ≤ 5 := min_le_right _ _
  have hu : x < 21/200*t := by
    unfold t
    rcases le_total (o:ℝ) 5 with hl|hl
    · rwa [min_eq_left hl]
    · rw [min_eq_right hl]; linarith only [h2]
  have hy : x+o*log decay < 21/200*t+t*log decay :=
    add_lt_add_of_lt_of_le hu (mul_le_mul_of_nonpos_right (min_le_left _ _)
      (log_nonpos dec_pos.le dec_le))
  have hz := exp_lt_exp.mpr hy
  rw [exp_add x,exp_nat_mul,exp_log dec_pos] at hz
  linarith only [exp_lt_exp.mpr hu,hz,dec_segment ht hq]

end Schrijver.Exterior

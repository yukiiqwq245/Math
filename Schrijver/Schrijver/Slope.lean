import Schrijver.OpenDefs
import Schrijver.Delete

/-! # A uniform slope for the second direction in (10)

The same argument works for all real q at least two. We use the
trapezoid estimate from the second deletion.
-/
noncomputable section
namespace Schrijver.Open
open Real

def weight (q : ℝ) : ℝ := (2*q-1)/(3*(q-1))

theorem weight_pos {q : ℝ} (hq : 2 ≤ q) : 0 < weight q := by
  exact div_pos (by linarith) (by linarith)

theorem weight_G {q : ℝ} (hq : 2 ≤ q) : 4*q*G (1/q)/3 ≤ weight q := by
  have hp : 0 < q := by linarith
  have h1 : 0 < q-1 := by linarith
  have hx : 1 ≤ q/(q-1) := by rw [le_div_iff₀ h1]; linarith
  have ht := Deletion.trapezoid hx
  have he : 1-1/q = (q/(q-1))⁻¹ := by field_simp
  rw [G,he,log_inv,neg_neg]
  refine le_trans (b:=4*q*((q/(q-1)-1/(q/(q-1)))/2/2)/3) ?_ ?_
  · gcongr
  · rw [weight]
    field_simp
    linarith

theorem small_interval {D n : ℝ} (h : 2 ≤ n) (hd : n ≤ D) :
    (D+2*(D+2-n)-1)*Z D n ≤ D := by
  let q := D+2-n
  have hq : 2 ≤ q := by unfold q; linarith
  have hq' : q ≤ D := by unfold q; linarith
  have hp : 0 < D := by linarith
  have hq0 : 0 < q := by linarith
  change (D+2*q-1)*((n-1)/(D*q)) ≤ D
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he : (D+2*q-1)*(n-1) = D^2+q*D-(2*q-1)*(q-1) := by unfold q; ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hq' hp.le,
    mul_le_mul_of_nonneg_right hq (sq_nonneg D),
    mul_nonneg (show 0 ≤ 2*q-1 by linarith) (show 0 ≤ q-1 by linarith)]

theorem ratio_slope {D n t : ℝ} (hn : 2 ≤ n) (hd : n ≤ D)
    (ht : t ≤ Z D n) : weight (D+2-n)*(D-n*t) ≤ D*(1-t) := by
  let q := D+2-n
  have hq : 2 ≤ q := by unfold q; linarith
  have hh : (D+2*q-1)*t ≤ D :=
    (mul_le_mul_of_nonneg_left ht (by linarith)).trans (small_interval hn hd)
  have hq0 : 0 < q-1 := by linarith
  change ((2*q-1)/(3*(q-1)))*(D-n*t) ≤ D*(1-t)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have he : D*(1-t)*(3*(q-1)) - (2*q-1)*(D-n*t) = (q-2)*(D-(D+2*q-1)*t) := by
    unfold q
    ring
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hh))

theorem deriv_cost {D n t : ℝ} (hn : 1 ≤ n) (hd : n ≤ D)
    (ht : 0 ≤ t) (hu : t < 1) :
    HasDerivAt (cost D n) (1/(2*(D-n*t))) t := by
  have h0 : 0 < D := by linarith
  have hn0 : 0 < n := by linarith
  have hx := (scale_le hn hd ht).trans_lt hu
  have hp : 0 < 1-n*t/D := by linarith
  have hq : 0 < D-n*t := by nlinarith
  have hf := (((deriv_G hx).comp t (((hasDerivAt_id' t).const_mul n).div_const D)).div_const n)
  unfold cost
  convert! hf using 1
  rw [show 1-n*t/D = (D-n*t)/D by field_simp]
  field_simp

theorem slope {D n t : ℝ} (hn : 2 ≤ n) (hd : n ≤ D)
    (ht : 0 ≤ t) (hu : t < 1) :
    HasDerivAt (fun x => cost (D-1) (n-1) x - cost D n x)
      ((1-t)/(2*(D-n*t)*(D-1-(n-1)*t))) t := by
  have h0 : 0 < D-n*t := by nlinarith
  have h1 : 0 < D-1-(n-1)*t := by nlinarith
  have hf := (deriv_cost (by linarith : 1 ≤ n-1) (by linarith : n-1 ≤ D-1) ht hu).sub
    (deriv_cost (by linarith : 1 ≤ n) hd ht hu)
  convert! hf using 1
  have hfr (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      (a-b)/(2*a*b) = 1/(2*b)-1/(2*a) := by field_simp
  rw [show 1-t = (D-n*t)-(D-1-(n-1)*t) by ring]
  exact hfr _ _ h0 h1

end Schrijver.Open

import Schrijver.ExteriorSlopes

/-! # The two scalar envelopes for an exterior cut -/
noncomputable section
namespace Schrijver.Exterior
open Real Finset Scalar Loop Network Subdivision
open scoped Classical

variable {d a b l E z x : ℝ}


theorem coefficient (hd : 16 ≤ d) (hl : 2*d+3 ≤ 3*l) (hz : 2 ≤ z) (he : 0 ≤ E) :
    d*(E*(z/((l+z)*(l+1)))/2+13/20*(1/(l+1)-z/((l+z)*(l+1)))*z)
      ≤ z*(39/40+9*(E/d)/8)/(1+6/d) := by
  have hp : 0 < d := by linarith
  have hq : 0 < l := by linarith
  have hr : 0 < z := by linarith
  have hu : E/l ≤ 3/2*(E/d) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hl he,he]
  have hv : 2*d/3*(1+6/d) ≤ (l+z)*(l+1)/l := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hl hq.le,mul_le_mul_of_nonneg_right hz hq.le,hr]
  calc
    _ = z*d/2*((E/l+13/10)/((l+z)*(l+1)/l)) := by field_simp; ring
    _ ≤ z*d/2*((3/2*(E/d)+13/10)/(2*d/3*(1+6/d))) := by gcongr
    _ = _ := by field_simp; ring

theorem single (hd : 16 ≤ d) (hl : 2*d+3 ≤ 3*l) :
    d^2*(1/((l+1)*(l+1)))/2 < log d-153/100 := by
  have hp : 0 < d := by linarith
  have hq : 0 < l := by linarith
  refine lt_of_le_of_lt (b:=9/8) ?_ (by linarith only [(range16 hd).1])
  field_simp
  nlinarith only [sq_le_sq₀ hp.le (show 0 ≤ 3*(l+1)/2 by positivity) |>.mpr
    (show d ≤ 3*(l+1)/2 by linarith)]

theorem coarse (hd : 16 ≤ d) (ha : 1/4 < log d/2 - d*a)
    (hl : 2*d+3 ≤ 3*l) (he : 3*E ≤ 2*d) :
    a+E*(1/(l+1))/2 < 21/40 := by
  have hp : 0 < d := by linarith
  have hq : 0 < l := by linarith
  have h1 : a < 1/40+3/(4*d) := by
    field_simp
    linarith only [ha,top_log hd]
  have h2 : E*(1/(l+1))/2 ≤ 1/2-3/(4*d) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ 2*d-3 by linarith),
      mul_le_mul_of_nonneg_left he hp.le,hd]
  linarith only [h1,h2]

end Schrijver.Exterior

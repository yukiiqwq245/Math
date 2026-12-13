import Schrijver.FullDerivative
import Schrijver.Bridge

/-! # Monotonicity at the two endpoints of the full-vertex comparison -/
noncomputable section
namespace Schrijver.Angle
open Real Binomial Finset

def W (t : ℕ) (x : ℝ) : ℝ := -log (angular t t x)

theorem Wtwo {x : ℝ} (hx : 0 ≤ x) :
    W 2 x = log (2/(1+x)) := by
  have hc : c 1 = 1/2 := by
    have h := c_step 0
    norm_num at h
    linarith
  have hi : angular 2 2 x = (2/(1+x))⁻¹ := by
    rw [show 2 = 2*1 by rfl,full_integral 1 hx,kernelPoly]
    norm_num [sum_range_succ,coeff,hc]
    ring
  rw [W,hi,log_inv,neg_neg]

theorem z_formula (d : ℕ) : (Scalar.z d:ℝ) = ((d:ℝ)-2)/(2*((d:ℝ)-1)) := by
  unfold Scalar.z
  push_cast
  rfl

theorem z_bounds {d : ℕ} (hd : 2 ≤ d) :
    0 ≤ (Scalar.z d:ℝ) ∧ (Scalar.z d:ℝ) ≤ 1/2 := by
  have h : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have h1 : 0 < (d:ℝ)-1 := by linarith
  rw [z_formula]
  exact ⟨div_nonneg (by linarith) (by positivity), (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem two_endpoint {d : ℕ} (hd : 4 ≤ d) {x : ℝ} (hx : 0 ≤ x)
    (hu : x ≤ Scalar.z d) :
    W 2 (Scalar.z d) + 2/((d:ℝ)-1)*Open.G (Scalar.z d) ≤
    W 2 x + 2/((d:ℝ)-1)*Open.G x := by
  have hb := z_bounds (by omega : 2 ≤ d)
  have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ)-1 := by linarith
  have h := LogBounds.from_derivative
    (f := fun z => log (1+z) - 2/((d:ℝ)-1)*Open.G z) hu (by
      intro z hz
      have ha : 0 ≤ z := hx.trans hz.1
      have hi : z ≤ 1/2 := hz.2.trans hb.2
      have hr : 0 < 1+z := by linarith
      have hv : 0 < 1-z := by linarith
      have hf := (((hasDerivAt_id' z).const_add 1).log hr.ne').sub
        ((Open.deriv_G (by linarith : z < 1)).const_mul (2/((d:ℝ)-1)))
      refine ⟨_,hf,?_⟩
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hd') (by linarith : 0 ≤ 1-z),hi])
  have hbn := hb.1
  rw [Wtwo hb.1,Wtwo hx,log_div (by norm_num) (by positivity),
    log_div (by norm_num) (by positivity)]
  linarith only [h]

theorem poly_pos (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < kernelPoly m x := by
  rw [← full_integral m hx]
  exact angular_pos le_rfl hx

theorem full_endpoint {d : ℕ} (hd : 2 ≤ d) (he : Even d) {x : ℝ} (hx : 0 ≤ x)
    (hu : x ≤ Scalar.z d) :
    W d (Scalar.z d) + (d:ℝ)/((d:ℝ)-1)*Open.G (Scalar.z d) ≤
    W d x + (d:ℝ)/((d:ℝ)-1)*Open.G x := by
  obtain ⟨m,hm⟩ := he
  have me : d = 2*m := by omega
  have hz := z_bounds hd
  have hm' : 1 ≤ m := by omega
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hdm : (d:ℝ) = 2*m := by exact_mod_cast me
  have hD : D m = (d:ℝ)-1 := by rw [D,hdm]
  have hp : 0 < (d:ℝ)-1 := by linarith
  have hv : (Scalar.z d:ℝ) = ((m:ℝ)-1)/D m := by
    rw [z_formula,hdm,D]
    have hl : 0 < 2*(m:ℝ)-1 := by linarith
    field_simp
  have hf := LogBounds.from_derivative
    (f := fun z => log (kernelPoly m z) - (d:ℝ)/((d:ℝ)-1)*Open.G z) hu (by
      intro z hz'
      have ha := hx.trans hz'.1
      have hb := hz'.2.trans hz.2
      have hq : 0 < 1-z := by linarith
      have hs := poly_pos m ha
      obtain ⟨u,hh,hl⟩ := derivative_bound hm' ha (hz'.2.trans_eq hv)
      have hder := (hh.log hs.ne').sub
        ((Open.deriv_G (by linarith : z < 1)).const_mul ((d:ℝ)/((d:ℝ)-1)))
      refine ⟨_,hder,?_⟩
      rw [hD,← hdm] at hl
      field_simp
      linarith only [hl])
  rw [W,W,me,full_integral _ (by rw [← me]; exact hz.1),full_integral _ hx]
  rw [← me]
  linarith only [hf]

end Schrijver.Angle

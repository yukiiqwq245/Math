import Schrijver.OpenDefs

/-! # An adjacent-capacity comparison

The left and right finite differences are bounded by the same
two logarithmic tangents. Summation will telescope.
-/
noncomputable section
namespace Schrijver.Open

theorem div_pair (a b c : ℝ) : a/(b*c) = a/b/c := by
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem upper_f {j x u r b : ℝ} (hj : 0 ≤ j) (h0 : 0 ≤ u) (hx : x < 1)
    (hu : u ≤ x) (hb : b < 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : r*x-r*b ≤ j*((1-r)*(x-u))) :
    G x - G (r*b) ≤ (j+1)*F r x - j*F r u := by
  have h1 := scaled_lt hr hr' hx
  have h2 := scaled_lt hr hr' hb
  have h3 := scaled_lt hr hr' (hu.trans_lt hx)
  have hu' : 0 < 1-u := by linarith
  have h4 := F_lower hx (hu.trans_lt hx) h1 h3
  have h5 := tangent h1 h2
  have h6 : (r*x-r*b)/(1-r*x) ≤ j * (2*(F r x-F r u)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 hj)
    rw [← mul_div_assoc, div_pair]
    exact div_le_div_of_nonneg_right (h.trans (le_div_iff₀ hu' |>.mpr
      (mul_le_of_le_one_right (mul_nonneg hj (mul_nonneg (sub_nonneg.mpr hr')
        (sub_nonneg.mpr hu))) (by linarith)))) (by linarith)
  unfold F at *
  linarith only [h5,h6]

theorem lower_f {j x v r b : ℝ} (hj : 0 ≤ j) (hx : x < 1)
    (hv : v < 1) (hb : b < 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : j*((1-r)*(b-v)) ≤ (x-b)*(1-r*v)) :
    (j+1)*F r b - j*F r v ≤ G x - G (r*b) := by
  have h1 := scaled_lt hr hr' hv
  have h2 := scaled_lt hr hr' hb
  have h3 := F_upper hb hv h2 h1
  have h4 := support hx hb
  have h5 : j * (2*(F r b-F r v)) ≤ (x-b)/(1-b) := by
    refine (mul_le_mul_of_nonneg_left h3 hj).trans ?_
    rw [← mul_div_assoc,mul_comm (1-b),div_pair]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith : 0 < 1-r*v)).mpr h)
      (by linarith)
  unfold F at *
  linarith only [h4,h5]

def ratio (D : ℝ) := D/(D+1)
def nextArg (D j : ℝ) := j * Z (D+1) j / D

theorem ratio_nn {D : ℝ} (hd : 0 < D) : 0 ≤ ratio D := by
  unfold ratio
  positivity

theorem ratio_le {D : ℝ} (hd : 0 < D) : ratio D ≤ 1 := by
  rw [ratio,div_le_iff₀ (by positivity)]
  linarith

theorem ratio_mul {D : ℝ} (hd : 0 < D) (j z : ℝ) :
    ratio D * (j*z/D) = j*z/(D+1) := by
  unfold ratio
  field_simp

theorem arg_next {D : ℝ} (hd : 0 < D) (j : ℝ) :
    ratio D * nextArg D j = arg (D+1) j := ratio_mul hd j _

theorem next_le {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) :
    nextArg D j ≤ arg D j := by
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Z_decr hj hd (by linarith : D ≤ D+1)) (by linarith))
    (by linarith)

end Schrijver.Open

import Schrijver.LastStep

/-! # Monotonicity of the last open increment -/
noncomputable section
namespace Schrijver.Profile
open Real Scalar

def partLog (x : ℝ) := log (2*(x-1)/x)/2

theorem r_delta {a : ℝ} (ha : 18 ≤ a) :
    (a-1)*(partLog (a+2)-partLog a) ≤ 1/(a+2) := by
  have h0 : 0 < a := by linarith
  have h1 : 0 < a-1 := by linarith
  have h2 : 0 < a+2-1 := by linarith
  have ht := Est.tangent (by positivity : 0 < 2*(a+2-1)/(a+2))
    (by positivity : 0 < 2*(a-1)/a)
  unfold partLog
  rw [← sub_div]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht
    (by norm_num : (0:ℝ) ≤ 2)) h1.le).trans_eq ?_
  field_simp
  ring

theorem coupled {a b v : ℝ} (ha : 18 ≤ a) (hb : b ≤ v)
    (hp : 0 ≤ b) (hu : b < log a/2) :
    (a-1)*(b/a - v/(a+2)) ≤ log a/(a+2) := by
  have h0 : 0 < a := by linarith
  have h1 : 0 < a-1 := by linarith
  refine le_trans (b:=(a-1)*(b/a-b/(a+2))) ?_ ?_
  · gcongr
  · field_simp
    linarith only [hp,mul_lt_mul_of_pos_right hu h0]

theorem r_pos {a : ℕ} (ha : 18 ≤ a) : 0 < smallR a := by
  have hp := (r_bounds ha).1
  exact pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ) < 17/60) hp) (by positivity)

theorem r_fall {a : ℕ} (ha : 18 ≤ a) : smallR (a+2) < smallR a := by
  have h : 18 ≤ (a:ℝ) := by exact_mod_cast ha
  have hp : 0 < (a:ℝ)-1 := by linarith
  have ht := coupled h (T_mono (by omega : 1 ≤ a) (by omega : a ≤ a+2))
    (T_nonneg (by omega)) (T_small ha).2
  have h1 : (1+log a)/((a:ℝ)+2) < 1/4 := by
    rw [div_lt_iff₀ (by linarith : 0 < (a:ℝ)+2)]
    linarith [(Est.range18 h).2]
  rw [add_div] at h1
  have hr : 1/4 < ((a:ℝ)-1)*smallR a := by
    have hl := (r_bounds ha).1
    have hx := mul_nonneg (sub_nonneg.mpr h) (r_pos ha).le
    linarith
  have h2 : ((a:ℝ)-1)*smallR a = partLog a-openSum a/a := by
    rw [smallR,partLog,mul_div_cancel₀ _ hp.ne']
  have h3 : ((a:ℝ)+1)*smallR (a+2) = partLog (a+2)-openSum (a+2)/(a+2) := by
    rw [smallR,Nat.cast_add,Nat.cast_ofNat,partLog,
      show (a:ℝ)+2-1 = a+1 by ring,mul_div_cancel₀ _ (by linarith : (a:ℝ)+1 ≠ 0)]
  have h4 : ((a:ℝ)-1)*(((a:ℝ)+1)*smallR (a+2)-((a:ℝ)-1)*smallR a) < 1/4 := by
    rw [h2,h3]
    linarith only [r_delta h,ht,h1]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ ((a:ℝ)-1)*((a:ℝ)+1))
  linarith only [h4,hr]

end Schrijver.Profile

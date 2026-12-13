import Schrijver.Estimates
import Schrijver.GraphValues

/-! # The contribution from the complete-graph lower proxy

For d ≥ 18 even we use the integer Wallis estimate. At the lower
endpoint the coefficient 7/12 also suffices in place of 0.60.
-/
noncomputable section
namespace Schrijver.Profile
open Real Scalar

def base (d : ℕ) : ℝ :=
  d*(-(d:ℝ)*log (h d:ℝ)+(d+1:ℝ)*bar d - log d/2+3/4)

def barFun (x : ℝ) :=
  (log x + Wallis.C - 1/2)/x + 1/(8*x^2) - Wallis.C - log x/2

theorem bar_large {d : ℕ} (h : 12 < d) : bar d = barFun ((d:ℝ)+1) := by
  simp only [bar,if_neg (not_le.mpr h),barFun,Wallis.C]

theorem even_chi {d : ℕ} (he : Even d) :
    Wallis.err d = log (h d:ℝ) + Wallis.C + log d/2 + 1/(4*(d:ℝ)) := by
  obtain ⟨m,hm⟩ := he
  rw [Wallis.err,Wallis.chi,show d=2*m by omega,Angle.H_even]
  rfl

theorem base_formula {d : ℕ} (hd : 12 < d) (he : Even d) :
    base d =
    d*(1/2-((d:ℝ)-1)*log (1+1/(d:ℝ))/2 + 1/(8*(d+1:ℝ))) - (d:ℝ)^2*Wallis.err d := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hl : log (1+1/(d:ℝ)) = log ((d:ℝ)+1)-log d := by
    rw [show 1+1/(d:ℝ) = (d+1:ℝ)/d by field_simp,log_div (by positivity) hp.ne']
  rw [base,bar_large hd,barFun,even_chi he,hl]
  field_simp
  ring

theorem base_low {d : ℝ} (h : 18 ≤ d) :
    7/8 - 7/(12*d) <
    d*(1/2-(d-1)*(1/d-(1/d)^2/2+(1/d)^3/3)/2+1/(8*(d+1))) -
      d^2*(1/(24*d^3)) := by
  have hp : 0 < d := by linarith
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

theorem base_high {d : ℝ} (h : 18 ≤ d) :
    d*(1/2-(d-1)*(1/d-(1/d)^2/2+(1/d)^3/3-(1/d)^4/4)/2+1/(8*(d+1))) <
      7/8-1/(2*d) := by
  have hp : 0 < d := by linarith
  field_simp
  rw [← sub_pos]
  obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp h
  ring_nf
  positivity

theorem base_bounds {d : ℕ} (hd : 18 ≤ d) (he : Even d) :
    7/8-7/(12*(d:ℝ)) < base d ∧ base d < 7/8-1/(2*(d:ℝ)) := by
  have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have hq : 0 < (d:ℝ)-1 := by linarith
  obtain ⟨hl,hu⟩ := Wallis.wallis (by omega : 1 ≤ d)
  have hv := mul_nonneg hp.le hq.le
  have hx := mul_le_mul_of_nonneg_left (Est.cubic (by positivity : 0 ≤ 1/(d:ℝ))) hv
  have hy := mul_le_mul_of_nonneg_left (Est.quartic (by positivity : 0 ≤ 1/(d:ℝ))) hv
  rw [base_formula (by omega : 12 < d) he]
  constructor
  · linarith only [base_low h,hx,mul_le_mul_of_nonneg_left hu (sq_nonneg (d:ℝ))]
  · linarith only [base_high h,hy,mul_nonneg (sq_nonneg (d:ℝ)) hl]

end Schrijver.Profile

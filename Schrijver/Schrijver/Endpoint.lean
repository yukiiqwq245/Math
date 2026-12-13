import Schrijver.FiniteBounds

/-! # Lifting the endpoint tests to inequalities between real numbers

The full-vertex comparison is obtained by separating its two sides
at the same rational number used in the second-deletion estimate.
-/
noncomputable section
namespace Schrijver
open Real
namespace Deletion

theorem crossReal {d z I : ℝ} (hd : 0 < d) (hz : z < 1) (hI : 0 < I)
    (h : (1-z) * I^2 < (1+7/(12*d)+(7/(12*d))^2/2)^2) :
    d * log (√(1-z)*I) < 7/12 := by
  have hp : 0 < 1-z := by linarith
  have ht : 0 ≤ 7/(12*d) := by positivity
  have hc : (√(1-z)*I)^2 < (1+7/(12*d)+(7/(12*d))^2/2)^2 := by
    rwa [mul_pow,sq_sqrt hp.le]
  have hl : √(1-z)*I < 1+7/(12*d)+(7/(12*d))^2/2 := by
    by_contra! hn
    exact hc.not_ge (by gcongr)
  rw [mul_comm,← lt_div_iff₀ hd,show (7:ℝ)/12/d = 7/(12*d) by ring]
  exact (Real.log_lt_iff_lt_exp (by positivity)).mpr
    (hl.trans_le (quadratic_le_exp_of_nonneg ht))

theorem endpoint {d A B r L h M a b : ℝ}
    (hd : 0 < d) (hA : A = d*a) (hB : B = d*b)
    (ha : a = -L-d*b) (hs : 7/12 < B-A+d*r)
    (hm : d*M < 7/12) :
    -h - M + d*r > 2*a + d*b + (L-h-b+r*(d-1)) := by
  have hg : M < b-a+r := by
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith
  linarith

end Deletion
namespace Scalar

def M (d : ℕ) : ℝ := √(1 - (z d : ℝ)) * (I d : ℝ)

theorem cross_real {d : ℕ} (hd : 4 ≤ d) (hp : cross d) :
    (d:ℝ)*log (M d) < 7/12 := by
  have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hz : (z d:ℝ) < 1 := by
    unfold z
    push_cast
    rw [div_lt_iff₀ (by linarith : (0:ℝ) < 2*(d-1:ℝ))]
    linarith
  change 0 < I d ∧ (1-z d)*(I d)^2 < (1+7/(12*d:ℚ)+(7/(12*d:ℚ))^2/2)^2 at hp
  apply Deletion.crossReal (by linarith) hz
  · exact_mod_cast hp.1
  · have hx := (Rat.cast_lt (K:=ℝ)).mpr hp.2
    push_cast at hx
    exact hx

theorem finite_cross {d : ℕ} (hd : 4 ≤ d ∧ d ≤ 18 ∧ Even d) :
    (d:ℝ)*log (M d) < 7/12 := cross_real hd.1 (all_pass hd).2

end Scalar
end Schrijver

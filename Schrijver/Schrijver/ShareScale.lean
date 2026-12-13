import Schrijver.TailScale

/-! # Bernoulli bounds for two adjacent capacities -/
noncomputable section
namespace Schrijver.Open
open Real Finset
open scoped Classical

variable {D n j : ℝ}

theorem third_order (_hd : 1 ≤ D) (hn : 1 ≤ n) (hh : 3*n ≤ 2*D) :
    1-2/n ≤ (1-1/D)^3 := by
  have hp : 0 < D := by linarith
  have ha : 0 < n := by linarith
  have hz : 1/D ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  have hl : 3/D ≤ 2/n := (div_le_div_iff₀ hp ha).mpr hh
  have hx : 0 ≤ (1/D)^2*(3-1/D) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linear_combination hl + hx

theorem third_order_row (hd : 1 ≤ D) (hn : 1 ≤ n) (hh : 3*n ≤ 2*D)
    (hj : 1 ≤ j) (hs : j ≤ n) :
    1-3/j ≤ (1-1/n)*(1-1/D)^3 := by
  have hv : 1/n ≤ 1 := (div_le_iff₀ (by linarith : 0 < n)).mpr (by linarith)
  have ht : 3/n ≤ 3/j := by gcongr
  have hm := mul_le_mul_of_nonneg_left (third_order hd hn hh) (sub_nonneg.mpr hv)
  linear_combination ht + hm + 2 * sq_nonneg (1/n)

theorem second_order_row (hd : 1 ≤ D) (hn : 1 ≤ n) (hh : 3*n ≤ 2*D)
    (hj : 1 ≤ j) (hs : j ≤ n) :
    1-2/j ≤ (1-1/(2*n))*(1-1/D)^2 := by
  have hp : 0 < D := by linarith
  have ha : 0 < n := by linarith
  have hx : 1/(2*n) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hv : 2/D ≤ (3/2)/n := (div_le_div_iff₀ hp ha).mpr (by linarith)
  have ht : 2/n ≤ 2/j := by gcongr
  have hm := mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (1/D))
  have hu : 0 ≤ 1/n * (1/D) := by positivity
  linear_combination hv + ht + hm + hu

theorem margin_weights (hn : 1 ≤ n) :
    (n+1)*(1-1/n) ≤ n ∧ (n+1)*(1-1/(2*n))^2 ≤ n := by
  have hp : 0 < n := by linarith
  constructor <;> field_simp <;> linarith

end Schrijver.Open

import Schrijver.LogBounds

/-! A rational replacement for repeatedly evaluating the mixed moment
in (11), and a weaker second deletion hypothesis. -/

noncomputable section
open Real
namespace Schrijver
namespace Deletion

def mixture (s : ℝ) :=
  s^2/2 + 3*(1-s)^2/4 + √2*(1/π+1/2)*s*(1-s)

theorem lower43 : (23:ℝ)/80 < log (4/3) := by
  rw [log_div (by norm_num) (by norm_num), log_four_eq]
  linarith [log_two_gt_d9, log_three_lt_d9]

theorem cross_constant : √2*(1/π+1/2) ≤ 139/120 := by
  have h : √(2:ℝ) ≤ 99/70 := by
    rw [sqrt_le_left (by norm_num)]; norm_num
  have hp : 1/π ≤ (50:ℝ)/157 := by
    rw [div_le_iff₀ pi_pos]
    linarith [pi_gt_d2]
  calc
    _ ≤ (99:ℝ)/70*(50/157+1/2) := by gcongr
    _ ≤ _ := by norm_num

theorem mixture_pos {s : ℝ} (h : 0 ≤ s) (hu : s ≤ 1/3) : 0 < mixture s := by
  have hs : 0 < 1-s := by linarith
  unfold mixture
  positivity

theorem mixture_upper {s : ℝ} (h : 0 ≤ s) (hu : s ≤ 1/3) :
    mixture s ≤ (3/4) * ((1-2*s/9)/(1+2*s/9)) := by
  have hv : 0 ≤ 1-s := by linarith
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cross_constant h) hv
  calc
    _ ≤ s^2/2 + 3*(1-s)^2/4 + (139:ℝ)/120*s*(1-s) := add_le_add le_rfl hh
    _ ≤ _ := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 1+2*s/9)]
      have hp : 0 ≤ 9-17*s-22*s^2 := by nlinarith
      linarith only [mul_nonneg h hp]

theorem mixture_lower {s : ℝ} (h : 0 ≤ s) (hu : s ≤ 1/3) :
    log (4/3) + 4*s/9 ≤ -log (mixture s) := by
  have ha : 0 < 1-2*s/9 := by linarith
  have hb : 0 < 1+2*s/9 := by linarith
  have hm := log_le_log (mixture_pos h hu) (mixture_upper h hu)
  rw [log_mul (by norm_num) (div_pos ha hb).ne', log_div ha.ne' hb.ne',
      log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0)] at hm
  have ho := LogBounds.odds_ge (t:=2*s/9) (by positivity) (by linarith)
  rw [LogBounds.odds] at ho
  rw [log_div (by norm_num) (by norm_num)]
  linarith

theorem plain_lower {s : ℝ} (_h : 0 ≤ s) (hu : s ≤ 1/3) :
    log (4/3) + s/3 ≤ log (2 / (1 + (1-s)/2)) := by
  have he : 0 < 1-s/3 := by linarith
  have hw := log_le_sub_one_of_pos he
  have hm : (2:ℝ) / (1+(1-s)/2) = (4/3)/(1-s/3) := by
    have hb : 0 < 1+(1-s)/2 := by linarith
    field_simp
    ring
  rw [hm,log_div (by norm_num) he.ne']
  linarith

/-- Only two rational affine upper tests and a lower test on alpha are needed. -/
theorem pairTests {a b r s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/3)
    (ha : r ≤ a) (hb : s/9 ≤ a)
    (hx : 2*a+b-r ≤ 23/80) (hy : 2*(a+b-r) ≤ 23/80+4*s/9) :
    max (a+b) (2*a+b-r) < log (4/3) ∧
    a+2*(b-r) < log (2/(1+(1-s)/2)) ∧
    2*(a+b-r) < -log (mixture s) := by
  refine ⟨max_lt ?_ ?_, ?_, ?_⟩
  · linarith [lower43]
  · exact lt_of_le_of_lt hx lower43
  · linarith [plain_lower hs hu,lower43]
  · linarith [mixture_lower hs hu,lower43]

end Deletion
end Schrijver

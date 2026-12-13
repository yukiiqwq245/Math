import Schrijver.Gaps

/-! # The unused part of the first gap pays for the next two deletions -/
noncomputable section
namespace Schrijver.Profile
open Real Scalar Wallis

theorem D_lower {d : ℝ} (hd : 20 ≤ d) : (299:ℝ)/100 < log d := by
  exact Est.twenty.1.trans_le (log_le_log (by norm_num) hd)

theorem separated_B {d A B : ℝ} (hd : 20 ≤ d)
    (ha : 1/4 < log d/2-A) (hb : log d/2+C-(3*log d-2)/(2*d) < B) :
    log d/2+1/20 < B ∧ 3/10 < B-A := by
  have hp : 0 < d := by linarith
  have ht : (3*log d-2)/(2*d) ≤ 7/40 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(Est.range20 hd).2]
  constructor <;> linarith only [ht,ha,hb,Est.C_range.1]

theorem second_bound {d A B r : ℝ} (hd : 20 ≤ d)
    (ha : 1/4 < log d/2-A) (ha' : log d/2-A < 1/3)
    (hb : log d/2+C-(3*log d-2)/(2*d) < B) (hr : r < 35/100) :
    7/12 < B-A/2-r+9*A/(4*d) := by
  have hp : 0 < d := by linarith
  have ht : (3*log d-2)/(2*d)-9*A/(4*d) < 1/20 := by
    field_simp
    linarith only [ha',(Est.range20 hd).2,hd]
  linarith only [ht,hr,ha,hb,Est.C_range.1,D_lower hd]

theorem third_bound {d A B : ℝ} (hd : 20 ≤ d)
    (ha : 1/4 < log d/2-A) (ha' : log d/2-A < 1/3)
    (hb : log d/2+C-(3*log d-2)/(2*d) < B) :
    4/9 < B-A+3*A/d := by
  have hp : 0 < d := by linarith
  have ht : (3*log d-2)/(2*d) < 3*A/d := by
    field_simp
    linarith only [ha']
  linarith only [ht,hb,ha,Est.C_range.1]

theorem extra {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
    7/12 < (d:ℝ)*(beta (d-2)+1/2*gap d-smallR d-1/2*alpha d) ∧
    4/9 < (d:ℝ)*(beta (d-2)+gap d-alpha d) := by
  have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have hh := bounds (by omega : 16 ≤ d) he
  have h0 := gap_bound hd he
  have h1 := second_bound h hh.AV hh.VA hh.lower (r_bounds (by omega : 18 ≤ d)).2
  have h2 := third_bound h hh.AV hh.VA hh.lower
  have h3 : 3/2*alpha d < (d:ℝ)*gap d := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [h0]
  rw [show 9*((d:ℝ)*alpha d)/(4*d) = 9*alpha d/4 by field_simp] at h1
  rw [show 3*((d:ℝ)*alpha d)/d = 3*alpha d by field_simp] at h2
  unfold gap at h3 ⊢
  constructor <;> linarith only [h1,h2,h3]

end Schrijver.Profile

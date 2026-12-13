import Schrijver.Tests

/-! # Hand bounds for the second and third deletions

The second deletion uses the spare half-gap from the first one.
The third-deletion bound holds for every real D ≥ 3.
-/
noncomputable section
namespace Schrijver.Deletion
open Real Scalar

theorem trapezoid {x : ℝ} (h : 1 ≤ x) : log x ≤ (x-1/x)/2 := by
  have h0 := LogBounds.from_derivative (f:=fun y => (y-y⁻¹)/2-log y) h (by
    intro y hy
    have hp := zero_lt_one.trans_le hy.1
    have hi := hasDerivAt_id' y
    have h1 := ((hi.sub (hi.inv hp.ne')).div_const 2).sub (Real.hasDerivAt_log hp.ne')
    refine ⟨_,h1,?_⟩
    field_simp
    nlinarith [sq_nonneg (y-1)])
  norm_num at h0
  rw [one_div]
  linarith

theorem log_short {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1) :
    log (1+y) ≤ y/(1+y/3) := by
  refine (trapezoid (by linarith : 1 ≤ 1+y)).trans ?_
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hu)]

theorem second_log {d : ℝ} (hd : 4 ≤ d) : d/2 * log (d/(d-1)) ≤ 7/12 := by
  have h0 : 0 < d-1 := by linarith
  have h1 : 1 ≤ d/(d-1) := by rw [le_div_iff₀ h0]; linarith
  have hp : 0 < d := by linarith
  refine (mul_le_mul_of_nonneg_left (trapezoid h1) (by positivity : 0 ≤ d/2)).trans ?_
  calc
    _ = 1/2 + 1/(4*(d-1)) := by field_simp; ring
    _ ≤ 7/12 := by field_simp; linarith

theorem third_log {D : ℝ} (hd : 3 ≤ D) :
    (D+1)/2*log (1+5*D/(6*D^2+7*D-12)) < 4/9 := by
  have hp : 0 < D := by linarith
  have hq : 0 < 6*D^2+7*D-12 := by nlinarith
  have h1 : 5*D/(6*D^2+7*D-12) ≤ 1 := by rw [div_le_iff₀ hq]; nlinarith
  have hr := log_short (by positivity) h1
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (D+1)/2)) ?_
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  field_simp
  have hh : 0 < D*(D*6+7)-12 := by nlinarith
  field_simp
  nlinarith

theorem second_gain {d : ℕ} (hd : 4 ≤ d) (h : Tests d) :
    (alpha d - gap d)/2 < beta (d-2)-smallR d-log ((d:ℝ)/(d-1:ℝ))/2 := by
  have h1 : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ (d:ℝ))
  linarith only [second_log h1,h.second]

theorem spare {d : ℕ} (hd : 4 ≤ d) (h : Tests d) :
    alpha d < ((d:ℝ)-1)*gap d := by
  have h1 : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨ha,hg⟩ := h.nonneg hd
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ (d:ℝ))
  linarith only [h.diff, mul_nonneg hg.le
    (show 0 ≤ (d:ℝ)^2 - 3*d by nlinarith)]

theorem different_rows {d : ℕ} (hd : 4 ≤ d) (h : Tests d) {k : ℝ}
    (hk : (d:ℝ) ≤ 2*k) :
    0 < (-alpha d + k*gap d) +
      (beta (d-2)-smallR d-log ((d:ℝ)/(d-1:ℝ))/2) := by
  have hm := mul_le_mul_of_nonneg_right hk (h.nonneg hd).2.le
  linarith only [hm,second_gain hd h,spare hd h]

theorem third_total {d : ℕ} (hd : 4 ≤ d) (h : Tests d) :
    0 < -alpha d + gap d + beta (d-2) - 4/(9*(d:ℝ)) := by
  have h1 : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  rw [sub_pos,div_lt_iff₀ (by positivity)]
  linarith only [h.third]

end Schrijver.Deletion

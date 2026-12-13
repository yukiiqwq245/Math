import Schrijver.MeanEstimate
import Schrijver.GaussianUpper

/-! # The logarithmic reserve above the desired clique estimate -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

variable {r : ℝ}

def reserve (r : ℝ) := -1/2 + 1/(8*r) + 4/(5*r^2)

theorem gain_margin (hr : 21 ≤ r) :
    reserve r ≤ r*(-log (1+1/r)/2-1/(4*(r+1))) + log (1+2/r)/2 +
      meanGain r (tilt r) := by
  have hp : 0 < r := by linarith
  have h1 := mul_le_mul_of_nonneg_left (Est.cubic (show 0 ≤ 1/r by positivity)) hp.le
  have h2 := Est.quadratic (show 0 ≤ 2/r by positivity)
  have h3 : reserve r ≤ r*(-(1/r-(1/r)^2/2+(1/r)^3/3)/2-1/(4*(r+1))) +
      (2/r-(2/r)^2/2)/2 + (1/4 - 5/(4*r) - 2/(5*r^2)) := by
    unfold reserve
    field_simp
    rw [← sub_nonneg]
    obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hr
    ring_nf
    positivity
  linarith only [h1,h2,h3,mean_estimate hr]

theorem width_tilt {r : ℝ} (hr : 0 < r) :
    log (width (tilt r)) = -Wallis.C - log (1+2/r)/2 := by
  have hu : 0 < 1+2/r := by positivity
  rw [width_log (show 0 < tilt r by unfold tilt; positivity),
    show tilt r = (1+2/r)/2 by unfold tilt; ring,log_div hu.ne' two_ne_zero,
    Wallis.C,log_div pi_pos.ne' two_ne_zero]
  ring

theorem trial_term (n : ℕ) (hn : 0 < n) :
    -log (1+1/(n:ℝ))/2-1/(4*((n:ℝ)+1)) ≤
      log (Angle.H (n+1)) + Wallis.C + log n/2 := by
  have h := (Wallis.wallis (n:=n+1) (by omega)).1
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [Wallis.err,Wallis.chi,Nat.cast_add,Nat.cast_one,
    show (n:ℝ)+1 = n*(1+1/(n:ℝ)) by field_simp,
    log_mul hp.ne' (by positivity)] at h
  rw [show (n:ℝ)*(1+1/(n:ℝ)) = n + 1 by field_simp] at h
  linarith only [h]

end Schrijver.Circular

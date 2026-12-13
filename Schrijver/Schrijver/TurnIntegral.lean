import Schrijver.Recenter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Half-period averages and the doubling identity -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


theorem rotate {f : ℝ → ℝ} (hf : Function.Periodic f π) (t : ℝ) :
    (∫ x, f (x + t) ∂uniform) = ∫ x, f x ∂uniform := by
  have h := hf.intervalIntegral_add_eq (-(π/2)+t) (-(π/2))
  rw [show (-(π/2)+t)+π = π/2+t by ring,show -(π/2)+π = π/2 by ring] at h
  rw [integral_uniform,integral_uniform,intervalIntegral.integral_comp_add_right,h]

theorem rotate_double {f : ℝ → ℝ} (hf : Function.Periodic f π) (hc : Continuous f)
    (t : ℝ) : (∫ x, f (2*x+t) ∂uniform) = ∫ x, f x ∂uniform := by
  have h1 := hf.intervalIntegral_add_eq (-π) (-(π/2))
  rw [neg_add_cancel,show -(π/2)+π = π/2 by ring] at h1
  have ht := hf.intervalIntegral_add_eq (-π+t) (-π)
  rw [neg_add_cancel,show -π+t+π = t by ring] at ht
  have h2 := hf.intervalIntegral_add_eq t (-π)
  rw [neg_add_cancel,add_comm t π] at h2
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable (-π+t) t) (hc.intervalIntegrable t (π+t))
  rw [integral_uniform,integral_uniform,intervalIntegral.integral_comp_mul_left
    (fun y => f (y+t)) (by norm_num : (2:ℝ) ≠ 0),intervalIntegral.integral_comp_add_right,
    show 2 * -(π/2) = -π by ring,show 2 * (π/2) = π by ring,← hs,ht,h2,h1,smul_eq_mul]
  ring

def beam (n : ℕ) (x : ℝ) := |cos x| ^ n

theorem beam_periodic (n : ℕ) : Function.Periodic (beam n) π := by
  intro x
  simp [beam,cos_add_pi]

theorem beam_integral (n : ℕ) : (∫ t, beam n t ∂uniform) = Angle.H n := by
  rw [← cos_pow n]
  apply integral_congr_ae
  filter_upwards [ae_uniform] with t ht
  exact congrArg (· ^ n) (abs_of_pos (cos_pos_of_mem_Ioo ht))

theorem beam_shift (n : ℕ) (y : ℝ) :
    (∫ x, |cos (x-y)| ^ n ∂uniform) = Angle.H n :=
  (rotate (beam_periodic n) (-y)).trans (beam_integral n)

theorem beam_double (n : ℕ) (y : ℝ) :
    (∫ x, |cos (2*x+y)| ^ n ∂uniform) = Angle.H n :=
  (rotate_double (beam_periodic n) (by unfold beam; fun_prop) y).trans (beam_integral n)

end Schrijver.Circular

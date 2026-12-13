import Schrijver.Angles
import Schrijver.Majorant

/-! # Coefficient comparison for the angular integral -/
noncomputable section
namespace Schrijver.Angle
open Binomial Real Finset

theorem mixed_nonneg (p j : ℕ) : 0 ≤ mixed p j := by
  rw [← mean_const 0]
  apply mean_mono continuous_const (by fun_prop)
  intro x hx
  have h := sin_pos_of_mem_Ioo hx
  rw [pow_mul]
  exact mul_nonneg (pow_nonneg h.le _) (pow_nonneg (sq_nonneg _) _)

theorem mixed_factor {d j : ℕ} (hd : 2*(j+1) ≤ d) :
    mixed (d-2*(j+1)) (j+1) =
      ((2*(j:ℝ)+1)/((d:ℝ)-1-2*j))*mixed (d-2*j) j := by
  have hs := mixed_step (d-2*(j+1)) j
  rw [show d-2*(j+1)+2 = d-2*j by omega, Nat.cast_sub hd] at hs
  push_cast at hs
  have hd' : 2*((j:ℝ)+1) ≤ d := by exact_mod_cast hd
  rw [div_mul_eq_mul_div,eq_div_iff (by linarith : (d:ℝ)-1-2*j ≠ 0)]
  linarith only [hs]

theorem term_bound {n d j : ℕ} (hn : 1 ≤ n) (hd : n < d) (hj : 2*j ≤ n+1) :
    w n j * mixed (d-2*j) j ≤ H d * c j * ((n:ℝ)/(d-1:ℝ))^j := by
  have h0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 : (n:ℝ)+1 ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ)-1 := by linarith
  induction j with
  | zero => simp [w]
  | succ j ih =>
    have ha : 2*j ≤ n+1 := by omega
    have hb : 2*(j+1) ≤ d := by omega
    have he : 2*((j:ℝ)+1) ≤ n+1 := by exact_mod_cast hj
    have hq : 0 < (d:ℝ)-1-2*j := by linarith
    have hm : 0 ≤ (n:ℝ)-2*j := by linarith
    have hv : ((n:ℝ)-2*j)/((d:ℝ)-1-2*j) ≤ (n:ℝ)/(d-1:ℝ) := by
      rw [div_le_div_iff₀ hq hp]
      nlinarith
    let b := (2*(j:ℝ)+1)/(2*((j:ℝ)+1))
    have hb0 : 0 < b := by unfold b; positivity
    have hc : c (j+1) = c j*b := by
      unfold b
      rw [← mul_div_assoc,eq_div_iff (by positivity)]
      linarith only [c_step j]
    rw [mixed_factor hb, w, hc, pow_succ]
    calc
      _ = (w n j * mixed (d-2*j) j) * b * (((n:ℝ)-2*j)/((d:ℝ)-1-2*j)) := by
        unfold b; ring
      _ ≤ (H d * c j * ((n:ℝ)/(d-1:ℝ))^j)*b*((n:ℝ)/(d-1:ℝ)) := by
        have hh := H_pos d
        have hhp := c_pos j
        exact mul_le_mul (mul_le_mul_of_nonneg_right (ih ha) hb0.le) hv
          (by positivity) (by positivity)
      _ = _ := by ring

end Schrijver.Angle

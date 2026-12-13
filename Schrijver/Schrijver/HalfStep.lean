import Schrijver.HalfRate

/-! # Logarithmic growth of the moments with parameter one half -/
noncomputable section
namespace Schrijver.Angle
open Real Binomial Finset

theorem half_eq (t : ℕ) : angular t t (1/2) = mean (fun x => rho x^t) := by
  simp [← rad_mom,mom,rho,one]

theorem half_cost (t : ℕ) :
    angular t t (1/2) ≤
    2*((t:ℝ)+4)*(angular t t (1/2) - angular (t+1) (t+1) (1/2)) := by
  have hc := rho_cont
  have hl := mean_mono (rate_cont t) (by fun_prop) (fun x _ => rate_bound t x)
  rw [rate_integral,mean_sub (by fun_prop) (by fun_prop), mean_mul,
    mean_sub (by fun_prop) (by fun_prop)] at hl
  rw [half_eq,half_eq]
  exact sub_nonneg.mp hl

theorem half_step {t : ℕ} (ht : 2 ≤ t) :
    (log (3*((t:ℝ)+1))-log (3*(t:ℝ)))/6 ≤ W (t+1) (1/2)-W t (1/2) := by
  have h : 2 ≤ (t:ℝ) := by exact_mod_cast ht
  have hp : 0 < (t:ℝ) := by linarith
  have ht' := Est.tangent (by positivity : 0 < 3*((t:ℝ)+1)) (by positivity : 0 < 3*(t:ℝ))
  have hn := angular_pos (le_refl t) (by norm_num : (0:ℝ) ≤ 1/2)
  have hm := angular_pos (le_refl (t+1)) (by norm_num : (0:ℝ) ≤ 1/2)
  rw [W,W,neg_sub_neg]
  calc
    _ ≤ (3*((t:ℝ)+1)-3*t)/(3*t)/6 := by gcongr
    _ ≤ 1/(2*((t:ℝ)+4)) := by field_simp; linarith
    _ ≤ _ := by
      refine le_trans ?_ (Est.support hn hm)
      rw [div_le_div_iff₀ (by positivity) hn]
      linarith only [half_cost t]

theorem half_base : W 6 (1/2) = log (128/63) := by
  have he : angular 6 6 (1/2) = ((128:ℝ)/63)⁻¹ := by
    rw [full_integral 3 (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [kernelPoly,sum_range_succ,coeff,c_eq,Nat.centralBinom,Nat.choose]
  rw [W,he,log_inv,neg_neg]

theorem half_large {t : ℕ} (ht : 6 ≤ t) :
    log (3*(t:ℝ))/6 + Wallis.C/3 < W t (1/2) := by
  induction t,ht using Nat.le_induction with
  | base =>
    rw [half_base,Nat.cast_ofNat,show (3:ℝ)*6=18 by norm_num]
    have hl := log_le_log (by norm_num : (0:ℝ) < 2)
      (by norm_num : (2:ℝ) ≤ 128/63)
    linarith [Est.eighteen.2,Est.C_range.2,log_two_gt_d9]
  | succ t ht ih =>
    rw [Nat.cast_succ]
    linarith only [ih,half_step (by omega : 2 ≤ t)]

end Schrijver.Angle

import Schrijver.Cost

/-! # Averaging a radial parameter with one repeated factor -/
noncomputable section
namespace Schrijver.Angle
open Real Finset
open scoped Classical

open Scalar


variable {ι : Type} {N : Finset ι} {z : ι → ℝ} {t x y : ℝ}

theorem radial_tangent (ht : t ∈ Set.Ioo 0 π) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (2*rad x t^2)*(log (rad y t)-log (rad x t)) ≤ (y-x)*cos t^2 := by
  have hs := sin_pos_of_mem_Ioo ht
  have h1 := hs.trans_le (sin_le_rad hx t)
  have h2 := hs.trans_le (sin_le_rad hy t)
  have hh := Est.tangent (pow_pos h2 2) (pow_pos h1 2)
  rw [le_div_iff₀ (by positivity),log_pow,log_pow,Nat.cast_ofNat] at hh
  have h3 : rad x t ^2 = sin t^2 + x*cos t^2 := sq_sqrt (by positivity)
  have h4 : rad y t ^2 = sin t^2 + y*cos t^2 := sq_sqrt (by positivity)
  linarith only [hh,h3,h4]

theorem radial_mean (ht : t ∈ Set.Ioo 0 π) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : ∀ i ∈ N, 0 ≤ z i) (hm : 2*y + ∑ i ∈ N, z i = ((N.card:ℝ)+2)*x) :
    rad y t^2 * (∏ i ∈ N, rad (z i) t) ≤ rad x t^(N.card+2) := by
  have hs := sin_pos_of_mem_Ioo ht
  have hp := hs.trans_le (sin_le_rad hx t)
  have hq := hs.trans_le (sin_le_rad hy t)
  have hr (i : ι) (hi : i ∈ N) := hs.trans_le (sin_le_rad (hz i hi) t)
  rw [← Real.log_le_log_iff (mul_pos (pow_pos hq 2) (prod_pos hr)) (pow_pos hp _),
    log_mul (pow_pos hq 2).ne' (prod_pos hr).ne',log_pow,log_pow,log_prod (fun i hi => (hr i hi).ne')]
  push_cast
  apply le_of_mul_le_mul_left _ (show 0 < 2*rad x t^2 by positivity)
  have hh := sum_le_sum (fun i hi => radial_tangent ht hx (hz i hi))
  rw [← mul_sum,← sum_mul,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at hh
  linarith only [hh,radial_tangent ht hx hy,congrArg (fun a => a*cos t^2) hm]

theorem radial_integral {d : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : ∀ i ∈ N, 0 ≤ z i) (hm : 2*y + ∑ i ∈ N, z i = ((N.card:ℝ)+2)*x) :
    mean (fun t => sin t^(d-(N.card+2))*rad y t^2*(∏ i ∈ N, rad (z i) t)) ≤
      angular d (N.card+2) x := by
  apply mean_mono (Continuous.mul ((by fun_prop : Continuous
    (fun t => sin t^(d-(N.card+2)))).mul ((rad_cont _).pow 2))
    (continuous_finsetProd _ (fun _ _ => rad_cont _))) (kernel_cont _ _ _)
  intro t ht
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (radial_mean ht hx hy hz hm)
    (pow_nonneg (sin_pos_of_mem_Ioo ht).le _)

end Schrijver.Angle

import Schrijver.CorrCost

/-! # An extra quarter of the correction after the first deletion -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle
variable {d a j : ℕ}

theorem g_third {x y : ℝ} (hx : 1/3 ≤ x) (hy : y < 1) (hh : x ≤ y) :
    3*(y-x)/4 ≤ Open.G y - Open.G x := by
  have hp := sub_pos.mpr (hh.trans_lt hy)
  have hm := (le_div_iff₀ hp).mpr (show 3*(y-x)/2*(1-x) ≤ y-x by
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hx)])
  linarith only [hm.trans (Open.support hy (hh.trans_lt hy))]

theorem gain_one (ha : 4 ≤ a) (hd : a ≤ d) :
    corr d a/2+corr d a/4 ≤
      (Open.G (↑(d-1:ℕ)*localZ d 1/((d:ℝ)-1)) -
       Open.G (↑(d-1:ℕ)*localZ a 1/((d:ℝ)-1)))/(↑(d-1:ℕ):ℝ) := by
  have h1 : (4:ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) - 1 := by linarith
  have hf : 1/3 ≤ localZ a 1 := by
    rw [localZ_eq le_rfl (by omega),Nat.cast_one,le_div_iff₀ (by
      have : 0 < (a:ℝ)-1 := by linarith
      positivity)]
    linarith
  have hx := localZ_gap (by decide : 1 ≤ 1) (by omega : 1 < a) hd
  rw [Nat.cast_one,mul_one,show (1:ℝ)+1=2 by norm_num,div_eq_div_iff
    (by positivity) (by norm_num)] at hx
  have hb : localZ d 1-localZ a 1 = corr d a * ((d:ℝ)-1) := by linarith only [hx]
  have hh := g_third hf (localZ_range le_rfl (by omega : 1 < d)).2
    (sub_nonneg.mp (hb.symm ▸ mul_nonneg (corr_nn (by omega : 2 ≤ a) hd) hp.le))
  rw [hb] at hh
  rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,mul_div_cancel_left₀ _ hp.ne',
    mul_div_cancel_left₀ _ hp.ne',le_div_iff₀ hp]
  linarith only [hh]

end Schrijver.Loop

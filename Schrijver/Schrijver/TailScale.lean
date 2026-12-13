import Schrijver.OpenDefs

/-! # Quadratic scaling for the nonlinear part of the logarithm -/
noncomputable section
namespace Schrijver.Open
open Real Finset
open scoped Classical

def remG (x : ℝ) := G x - x/2

@[simp] theorem remG_zero : remG 0 = 0 := by simp [remG]

theorem remG_deriv {x : ℝ} (hx : x < 1) :
    HasDerivAt remG (x/(2*(1-x))) x := by
  unfold remG
  convert! (deriv_G hx).sub ((hasDerivAt_id' x).div_const 2) using 1
  have hp := sub_pos.mpr hx
  field_simp
  ring

theorem remG_inc {x y : ℝ} (hx : 0 ≤ x) (hh : x ≤ y) (hy : y < 1) :
    remG x ≤ remG y := by
  refine LogBounds.from_derivative hh ?_
  intro z hz
  exact ⟨_,remG_deriv (hz.2.trans_lt hy),div_nonneg (hx.trans hz.1)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (hz.2.trans hy.le)))⟩

theorem remG_nn {x : ℝ} (hx : 0 ≤ x) (hy : x < 1) : 0 ≤ remG x :=
  remG_zero ▸ remG_inc le_rfl hx hy

theorem remG_scale {r x : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) (hx : 0 ≤ x) (hu : x < 1) :
    remG (r*x) ≤ r^2*remG x := by
  let f := fun t => r^2*remG t - remG (r*t)
  have hh : f 0 ≤ f x := by
    apply LogBounds.from_derivative hx
    intro t ht
    have hm := ht.2.trans_lt hu
    have hn := scaled_lt hr hs hm
    have hp := (remG_deriv hn).comp t ((hasDerivAt_id' t).const_mul r)
    refine ⟨_,((remG_deriv hm).const_mul (r^2)).sub hp,sub_nonneg.mpr ?_⟩
    change (r*t / (2*(1-r*t)))*(r*1) ≤ r^2*(t/(2*(1-t)))
    rw [show (r*t / (2*(1-r*t)))*(r*1) = r^2*t/(2*(1-r*t)) by ring,
      ← mul_div_assoc]
    have h0 := ht.1
    have h1 := sub_pos.mpr hm
    gcongr
    exact mul_le_of_le_one_left h0 hs
  simpa [f] using hh

theorem remG_bound {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x < 1)
    (hr : 0 ≤ r) (hs : r ≤ 1) (hh : y ≤ r*x) : remG y ≤ r^2*remG x :=
  (remG_inc hy hh (scaled_lt hr hs hu)).trans (remG_scale hr hs hx hu)

end Schrijver.Open

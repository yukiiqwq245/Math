import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! # A rational bracket for a logarithm
The error is controlled by one positive rational derivative. No numerical
evaluation of a real transcendental function is part of the checker.
-/
noncomputable section
open Real Set
namespace Schrijver
namespace LogBounds

theorem from_derivative {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : f a ≤ f b := by
  have m : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx
      obtain ⟨d,hd,_⟩ := h x hx
      exact hd.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨d,hd,_⟩ := h x (interior_subset hx)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d,hd,hn⟩ := h x (interior_subset hx)
      rwa [hd.deriv]
  exact m (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

def odds (x : ℝ) := Real.log (1+x) - Real.log (1-x)

theorem deriv_odds {x : ℝ} (hx : 0 ≤ x) (h : x < 1) :
    HasDerivAt odds (2 / (1-x^2)) x := by
  have ha : 0 < 1+x := by linarith
  have hb : 0 < 1-x := by linarith
  have hp : 1-x^2 = (1+x)*(1-x) := by ring
  have id := hasDerivAt_id' x
  have hd := ((id.const_add 1).log ha.ne').sub ((id.const_sub 1).log hb.ne')
  unfold odds
  convert! hd using 1
  rw [hp]; field_simp; ring

/-- Elementary lower bound, also valid outside the approximation interval. -/
theorem odds_ge {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) : 2*t ≤ odds t := by
  have h := from_derivative (f:=fun u => odds u - 2*u) ht (by
    intro x hx
    have h1 := hx.2.trans_lt hu
    have hz : 0 < 1-x^2 := by nlinarith [hx.1]
    refine ⟨_,(deriv_odds hx.1 h1).sub ((hasDerivAt_id' x).const_mul 2),?_⟩
    rw [sub_nonneg, le_div_iff₀ hz]
    nlinarith)
  simp only [odds, add_zero, sub_zero, log_one, mul_zero] at h
  unfold odds
  linarith

theorem lower {x : ℝ} (h : 1 ≤ x) : 2*(x-1)/(x+1) ≤ Real.log x := by
  have hx : 0 < x := zero_lt_one.trans_le h
  let y := (x-1)/(x+1)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr h) (by positivity)
  have lt : y < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have he : odds y = Real.log x := by
    rw [odds, ← Real.log_div (by linarith) (by linarith)]
    congr 1
    rw [div_eq_iff (by linarith)]
    dsimp [y]
    field_simp
    ring
  rw [← he, mul_div_assoc]
  exact odds_ge hy lt

def pade (x : ℝ) := 2*x*(15-4*x^2)/(3*(5-3*x^2))

theorem deriv_error {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    HasDerivAt (fun t => odds t - pade t)
      (8*x^6/((1-x^2)*(5-3*x^2)^2)) x := by
  have hq : 0 < 1-x^2 := by nlinarith
  have hd : 0 < 5-3*x^2 := by linarith
  have z := hasDerivAt_id' x
  have zz := z.pow 2
  have num := (z.const_mul 2).mul ((zz.const_mul 4).const_sub 15)
  have den := ((zz.const_mul 3).const_sub 5).const_mul 3
  have h := (deriv_odds hx hu).sub (num.div den (by dsimp; positivity))
  unfold pade
  convert! h using 1
  norm_num [Pi.pow_apply, Pi.mul_apply]
  rw [div_eq_iff (mul_pos hq (pow_pos hd 2)).ne']
  rw [sub_mul]
  field_simp [hd.ne',hq.ne']
  rw [eq_div_iff (by linarith : 5-x^2*3 ≠ 0)]
  ring

theorem bracket {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/10) :
    pade t ≤ odds t ∧ odds t ≤ pade t + t^7/20 := by
  have h (x : ℝ) (hx : x ∈ Icc 0 t) :
      0 ≤ 8*x^6/((1-x^2)*(5-3*x^2)^2) ∧
      8*x^6/((1-x^2)*(5-3*x^2)^2) ≤ 7*x^6/20 := by
    have he : x^2 ≤ 1/100 := by nlinarith [hx.1, hx.2]
    have ha : (99:ℝ)/100 ≤ 1-x^2 := by linarith
    have hb : (497:ℝ)/100 ≤ 5-3*x^2 := by linarith
    have hc : (24:ℝ) ≤ (1-x^2)*(5-3*x^2)^2 := calc
      _ ≤ (99:ℝ)/100 * (497/100)^2 := by norm_num
      _ ≤ _ := by gcongr
    constructor
    · exact div_nonneg (by positivity) (by linarith)
    · rw [div_le_iff₀ (by linarith : 0 < (1-x^2)*(5-3*x^2)^2)]
      have hx6 : 0 ≤ x^6 := by positivity
      linarith only [mul_le_mul_of_nonneg_left hc hx6, hx6]
  have hl := from_derivative (f:=fun u => odds u-pade u) ht (by
    intro x hx
    exact ⟨_,deriv_error hx.1 (by linarith [hx.2]),(h x hx).1⟩)
  have hr := from_derivative (f:=fun u => u^7/20-(odds u-pade u)) ht (by
    intro x hx
    refine ⟨_,(((hasDerivAt_id' x).pow 7).div_const 20).sub
      (deriv_error hx.1 (by linarith [hx.2])),?_⟩
    norm_num
    linarith [(h x hx).2])
  have h0 : odds 0 = 0 := by simp [odds]
  have p0 : pade 0 = 0 := by simp [pade]
  rw [h0,p0] at hl hr
  constructor <;> linarith

end LogBounds
end Schrijver

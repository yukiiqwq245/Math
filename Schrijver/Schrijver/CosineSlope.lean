import Schrijver.LayerLevels

/-! # Strong concavity of the logarithm of cosine -/
noncomputable section
namespace Schrijver.Marginal
open Real Finset
open scoped Classical

open MeasureTheory
open scoped ENNReal
open Schrijver.Circular

variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}

def bump (x : ℝ) := log (cos x) + x^2/2
def slope (x : ℝ) := x - tan x

theorem inside_between {u : ℝ} (hx : x ∈ interval) (hy : y ∈ interval)
    (hu : u ∈ Set.Icc x y) : u ∈ interval :=
  ⟨hx.1.trans_le hu.1,hu.2.trans_lt hy.2⟩

theorem slope_anti (hx : x ∈ interval) (hy : y ∈ interval) (h : x ≤ y) :
    slope y ≤ slope x := by
  have hh := LogBounds.from_derivative (f:=fun z => tan z - z) h (by
    intro z hz
    have hc := cos_pos_of_mem_Ioo (inside_between hx hy hz)
    refine ⟨_,(hasDerivAt_tan hc.ne').sub (hasDerivAt_id' z),?_⟩
    rw [sub_nonneg,le_div_iff₀ (by positivity)]
    linarith only [sin_sq_add_cos_sq z,sq_nonneg (sin z)])
  unfold slope
  linarith only [hh]

theorem deriv_bump (hx : x ∈ interval) : HasDerivAt bump (slope x) x := by
  have hc := cos_pos_of_mem_Ioo hx
  have hd := ((hasDerivAt_cos x).log hc.ne').add (((hasDerivAt_id' x).pow 2).div_const 2)
  unfold bump slope
  convert! hd using 1
  rw [tan_eq_sin_div_cos]
  norm_num
  ring

theorem bump_tangent (hx : x ∈ interval) (hy : y ∈ interval) :
    bump y ≤ bump x + slope x*(y-x) := by
  rcases le_total x y with h|h
  · have hh := LogBounds.from_derivative (f:=fun z => slope x*z-bump z) h (by
      intro z hz
      have ht := inside_between hx hy hz
      refine ⟨_,((hasDerivAt_id' z).const_mul _).sub (deriv_bump ht),?_⟩
      rw [mul_one,sub_nonneg]; exact slope_anti hx ht hz.1)
    linarith only [hh]
  · have hh := LogBounds.from_derivative (f:=fun z => bump z-slope x*z) h (by
      intro z hz
      have ht := inside_between hy hx hz
      refine ⟨_,(deriv_bump ht).sub ((hasDerivAt_id' z).const_mul _),?_⟩
      rw [mul_one,sub_nonneg]; exact slope_anti ht hx hz.2)
    linarith only [hh]

theorem log_cosine_mix (hx : x ∈ interval) (hy : y ∈ interval)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    a*log (cos x)+b*log (cos y)+a*b/2*(x-y)^2 ≤ log (cos (a*x+b*y)) := by
  have hm := blend_mem hx hy ha hb he
  have hh := add_le_add (mul_le_mul_of_nonneg_left (bump_tangent hm hx) ha)
    (mul_le_mul_of_nonneg_left (bump_tangent hm hy) hb)
  unfold bump at hh
  rw [show b = 1-a by linarith] at hh ⊢
  linarith only [hh]

end Schrijver.Marginal

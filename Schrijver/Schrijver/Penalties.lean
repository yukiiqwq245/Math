import Schrijver.Circle
import Schrijver.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Polynomial bounds for the cost of an edge and a vertex -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

variable {x y u v c w : ℝ}

def node (c u : ℝ) :=
  (1-c)*u + (1/2-c/3)*u^2 + (1/3-8*c/45)*u^3

def penalty (w : ℝ) := w/2 + w^2/4 + w^3/6 + 5*w^4

theorem penalty_lower (hw : 0 ≤ w) : w/2 ≤ penalty w := by
  unfold penalty
  linarith [sq_nonneg w, pow_nonneg hw 3, pow_nonneg hw 4]

theorem penalty_big (hw : 9/10 ≤ w) : 39/10 ≤ penalty w := by
  have hz : 0 ≤ w := by linarith
  calc
    _ ≤ penalty (9/10) := by norm_num [penalty]
    _ ≤ penalty w := by unfold penalty; gcongr

theorem penalty_log (hw : 0 ≤ w) (hs : w ≤ 9/10) :
    -penalty w ≤ log (1-w) / 2 := by
  have h := LogBounds.from_derivative (f:=fun x => penalty x + log (1-x)/2) hw (by
    intro x hx
    have hp : 0 < 1 - x := by linarith [hx.2]
    have z := hasDerivAt_id' x
    refine ⟨_,((((z.div_const 2).add ((z.pow 2).div_const 4)).add
      ((z.pow 3).div_const 6)).add ((z.pow 4).const_mul 5)).add
      (((z.const_sub 1).log hp.ne').div_const 2),?_⟩
    norm_num
    have ha := mul_nonneg (pow_nonneg hx.1 3) (show 0 ≤ 39 - 40*x by linarith [hx.2])
    field_simp
    linarith only [ha])
  norm_num [penalty] at h ⊢
  linarith

theorem node_upper (hc : 1/2 ≤ c) (hu : 0 ≤ u) :
    node c u ≤ u/2 + u^2/3 + 11*u^3/45 := by
  unfold node
  linarith only [mul_le_mul_of_nonneg_right hc hu,
    mul_le_mul_of_nonneg_right hc (sq_nonneg u),
    mul_le_mul_of_nonneg_right hc (pow_nonneg hu 3)]

theorem node_small (hc : 1/2 ≤ c) (x : ℝ) : node c (sin x ^ 2) ≤ 11/10 := by
  have hh : sin x ^ 2 ≤ 1 := by linarith [sin_sq_add_cos_sq x,sq_nonneg (cos x)]
  refine (node_upper hc (sq_nonneg _)).trans ?_
  linarith only [hh,pow_le_one₀ (sq_nonneg _) hh (n:=2),
    pow_le_one₀ (sq_nonneg _) hh (n:=3)]

theorem node_tan (hc : 1/2 ≤ c) (hx : x ∈ interval) :
    node c (sin x ^ 2) ≤ tan x ^ 2 / 2 := by
  refine (node_upper hc (sq_nonneg _)).trans ?_
  have hh := cos_pos_of_mem_Ioo hx
  rw [tan_eq_sin_div_cos,div_pow]
  field_simp
  rw [cos_sq']
  linarith only [sq_nonneg (sin x ^ 2), sq_nonneg (sin x ^ 3), sq_nonneg (sin x ^ 4)]

end Schrijver.Circular

import Schrijver.GroundShift

/-! # A two-column estimate by completing the square -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


open Marginal
variable {k o : V} {a b t r : ℝ}


variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}


omit [Fintype V] in
theorem residual_point (hl : 0 < l) (hu : 0 ≤ u) (hw : 0 ≤ w) (t : ℝ) :
    0 ≤ l*t^2 + 2*u*t - 2*w*t + (u^2+w^2)/l := by
  field_simp
  linarith only [sq_nonneg (l*t+u-w),mul_nonneg hu hw]

omit [Fintype V] in
theorem residual_sq (hs : T ⊆ S) (u : ℝ) :
    (∑ k ∈ S, (if k ∈ T then u else 0)^2) = (T.card:ℝ)*u^2 := by
  simp only [ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul]

omit [Fintype V] in
theorem residual_mul (hs : T ⊆ S) (u : ℝ) (x : V → ℝ) :
    (∑ k ∈ S, 2*(if k ∈ T then u else 0)*x k) = 2*u*(∑ k ∈ T, x k) := by
  simp only [mul_ite,mul_zero,ite_mul,zero_mul,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr hs,mul_sum]

theorem ground_residual (h : Confined G S W) (hl : 0 < l) (hs : l ≤ S.card - (W.card:ℝ))
    (i j : V) (hu : 0 ≤ u) (hw : 0 ≤ w) (x : V → ℝ) :
    0 ≤ grounded G S x + 2*u*(∑ k ∈ lost G S i, x k) - 2*w*(∑ k ∈ lost G S j, x k) +
      (gaps G S i * u^2 + gaps G S j * w^2)/l := by
  have hp (k : V) := residual_point hl
    (show 0 ≤ if k ∈ lost G S i then u else 0 by split <;> first | assumption | exact le_rfl)
    (show 0 ≤ if k ∈ lost G S j then w else 0 by split <;> first | assumption | exact le_rfl) (x k)
  have hh := sum_nonneg (s:=S) (fun k _ => hp k)
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,
    residual_mul (lost_sub _ _ _),residual_mul (lost_sub _ _ _),
    ← sum_div,sum_add_distrib,residual_sq (lost_sub _ _ _),residual_sq (lost_sub _ _ _)] at hh
  unfold gaps
  linarith only [hh,grounded_lower h hs x]

end Schrijver.Circular

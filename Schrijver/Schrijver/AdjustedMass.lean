import Schrijver.EdgeSlice

/-! # Log-concavity after removing the comparison Gaussian -/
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


theorem adjusted_log (G : SimpleGraph V) (r : ℝ) (h : short S (place o i j t x)) :
    0 < adjusted G S o i j r t x ∧
    log (adjusted G S o i j r t x) = 1/(2*r)*t^2 + log (form G S (place o i j t x)) := by
  rw [adjusted,strip_eq,if_pos h,log_mul (exp_pos _).ne' (form_positive G h).ne',log_exp]
  exact ⟨mul_pos (exp_pos _) (form_positive _ h),rfl⟩

theorem adjusted_short (h : 0 < adjusted G S o i j r t x) : short S (place o i j t x) := by
  by_contra hh
  rw [adjusted,strip_eq,if_neg hh,mul_zero] at h
  exact lt_irrefl _ h

omit [Fintype V] in
theorem adjust_gap {s E : ℝ} (hr : 0 < r) (h : (s-t)^2 ≤ r*E)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    a*(1/(2*r)*s^2) + b*(1/(2*r)*t^2) ≤ 1/(2*r)*(a*s+b*t)^2 + a*b/2*E := by
  have h' := mul_le_mul_of_nonneg_left h (mul_nonneg ha hb)
  field_simp
  rw [show b = 1-a by linarith] at h' ⊢
  linarith only [h']

theorem adjusted_mix (hr : 0 < r) (hji : j ≠ i) (hjo : j ≠ o) (h : Controls G S i j r) :
    Interpolates (adjusted G S o i j r) := by
  intro s t a b x y ha hb he hx hy
  have hs := adjusted_short hx
  have ht := adjusted_short hy
  have hm := short_blend hs ht ha.le hb.le he
  rw [← place_blend] at hm
  refine ⟨(adjusted_log G r hm).1,?_⟩
  rw [(adjusted_log G r hs).2,(adjusted_log G r ht).2,(adjusted_log G r hm).2,place_blend]
  have hc := h (place o i j s x - place o i j t y)
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,place_gap hji hjo,place_gap hji hjo] at hc
  linarith only [adjust_gap hr hc ha.le hb.le he,form_log_mix G hs ht ha.le hb.le he]

theorem adjusted_family (hr : 0 < r) (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) (hjo : j ≠ o)
    (h : Controls G S i j r) : Family (adjusted G S o i j r) := by
  constructor
  · intro t
    exact measurable_const.mul ((strip_meas G S o i j).comp (measurable_const.prodMk measurable_id))
  · exact fun _ _ => mul_nonneg (exp_pos _).le (mass_nonneg G 0 S _)
  · refine ⟨exp (1/(2*r)*(π/2)^2),fun t x => ?_⟩
    rw [adjusted]
    by_cases ht : t ∈ interval
    · have h1 : stripMass G S o i j t x ≤ 1 :=
        (le_abs_self _).trans (mass_bound G le_rfl S _)
      apply le_trans (mul_le_of_le_one_right (exp_pos _).le h1)
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr ((abs_lt.mpr ht).le.trans (le_abs_self _))) (by positivity))
    · rw [strip_out G hi hj hji hjo ht,mul_zero]
      exact (exp_pos _).le
  · exact adjusted_mix hr hji hjo h

end Schrijver.Circular

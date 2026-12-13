import Schrijver.Bell

/-! # Gaussian domination for the short-arc integral on the full space -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


theorem variance_identity (S : Finset V) (x : V → ℝ) :
    (∑ i ∈ S, x i)^2 + (∑ a ∈ web S, (x a.1-x a.2)^2) =
      S.card * (∑ i ∈ S, x i ^ 2) := by
  have h : (∑ a ∈ web S, 2*x a.1*x a.2) + (∑ a ∈ web S, (x a.1-x a.2)^2) =
      ∑ a ∈ web S, (x a.1 ^ 2 + x a.2 ^ 2) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [web_ends (fun i => x i^2)] at h
  rw [web_sq]
  linarith only [h]

theorem short_spread (h : short S x) :
    S.card * (∑ i ∈ S, x i ^ 2) ≤ (∑ i ∈ S, x i)^2 + (web S).card * (π/2)^2 := by
  rw [← variance_identity,← nsmul_eq_mul,← sum_const]
  apply add_le_add le_rfl
  refine sum_le_sum fun a ha => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h _ (mem_web ha).1 _ (mem_web ha).2.1).le _

theorem full_integrable (G : SimpleGraph V) {c : ℝ} (hc : 0 < c) (hs : 0 < S.card) :
    Integrable (localMass G c S) (region S) := by
  have hm := tensor_integrable S (mul_pos hc (Nat.cast_pos.mpr hs))
  apply (hm.const_mul (exp (c*((web S).card*(π/2)^2)))).mono'
    (mass_measurable _ _ _).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,← exp_add]
  unfold localMass
  split
  · rename_i hh
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (exp_pos _).le
      (form_bound _ _ _)).trans (exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left (short_spread hh) hc.le]))
  · rw [abs_zero]; exact (exp_pos _).le

theorem box_full (G : SimpleGraph V) {c : ℝ} (hc : 0 < c) (hs : 0 < S.card) :
    (∫ x, localMass G c S x ∂box V) ≤ ∫ x, localMass G c S x ∂region S := by
  rw [← restrict_region S]
  exact setIntegral_le_integral (full_integrable G hc hs)
    (Filter.Eventually.of_forall (fun _ => mass_nonneg _ _ _ _))

end Schrijver.Circular

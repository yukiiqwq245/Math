import Schrijver.ExteriorCost

/-! # A bound for finite averages of local masses -/
noncomputable section
namespace Schrijver.Exterior
open Real Finset Scalar Loop Network Subdivision Port
open scoped Classical

variable {A : Type} {d l E z : ℕ} {s : Finset A} {w : A → ℝ} {L : A → ℕ} {v : ℝ}

theorem mean_cap (h : Data d l z E)
    (hw : ∀ i ∈ s, w i ≤ exp (v + (plain d l z E + L i*gapFee l z/2)))
    (hs : ∀ i ∈ s, L i ≤ E)
    (hl : ∑ i ∈ s, (L i:ℝ) ≤ s.card*(extraLoops z:ℝ)) :
    ∑ i ∈ s, w i ≤ (s.card:ℝ)*exp (v+ceiling d l z E) := by
  rw [ceiling,min_def]
  split
  · rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => (hw _ hi).trans (exp_le_exp.mpr ?_)
    exact add_le_add le_rfl (h.gap_upper (hs i hi))
  have h1 : (∑ i ∈ s, w i) ≤ ∑ i ∈ s, exp (v+plain d l z E) *
      (1+13/20*gapFee l z*L i) := by
    refine sum_le_sum fun i hi => (hw _ hi).trans ?_
    rw [← add_assoc,exp_add]
    exact mul_le_mul_of_nonneg_left (h.gap_exp (hs i hi)) (exp_pos _).le
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at h1
  apply h1.trans
  rw [mid,← add_assoc,exp_add (v+plain d l z E),mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have hg := mul_le_mul_of_nonneg_left hl
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 13/20) h.gap_range.1)
  have hu := mul_le_mul_of_nonneg_left (add_one_le_exp (13/20*gapFee l z*extraLoops z))
    (Nat.cast_nonneg (α:=ℝ) s.card)
  linarith only [hg,hu]

end Schrijver.Exterior

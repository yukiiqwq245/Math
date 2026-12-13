import Schrijver.Fourier

/-! # The equal-weight product inequality for exterior factors -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

omit [Fintype V] in
theorem product_average (S : Finset V) {f : V → ℝ} (h : ∀ i ∈ S, 0 ≤ f i) :
    (S.card:ℝ) * (∏ i ∈ S, f i) ≤ ∑ i ∈ S, (f i)^S.card := by
  by_cases hh : ∃ i ∈ S, f i = 0
  · obtain ⟨i,hi,he⟩ := hh
    rw [prod_eq_zero hi he,mul_zero]
    exact sum_nonneg fun j hj => pow_nonneg (h j hj) _
  push Not at hh
  have hp (i) (hi : i ∈ S) : 0 < f i := lt_of_le_of_ne (h i hi) (hh i hi).symm
  let P := ∏ i ∈ S, f i
  have hP : 0 < P := prod_pos hp
  have h1 (i) (hi : i ∈ S) :
      ((S.card:ℝ) * log (f i) - log P + 1)*P ≤ f i ^ S.card := by
    have ht := pow_pos (hp i hi) S.card
    have he := log_le_sub_one_of_pos (div_pos ht hP)
    rw [log_div ht.ne' hP.ne',log_pow] at he
    exact (le_div_iff₀ hP).mp (by linarith only [he])
  have hh' := sum_le_sum h1
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at hh'
  have he : log P = ∑ i ∈ S, log (f i) := Real.log_prod hh
  rw [he,sub_self,zero_add,mul_one] at hh'
  exact hh'

omit [Fintype V] in
theorem product_restrict (hT : T ⊆ S) {f : V → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i ∈ S, i ∉ T → f i ≤ 1) :
    (∏ i ∈ S, f i) ≤ ∏ i ∈ T, f i := by
  rw [← prod_sdiff hT]
  exact mul_le_of_le_one_left (prod_nonneg (fun _ _ => hf _)) (prod_le_one
    (fun _ _ => hf _) (fun i hi => h _ (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2))

end Schrijver.Circular

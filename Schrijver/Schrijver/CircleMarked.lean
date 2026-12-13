import Schrijver.TrialMean
import Schrijver.Moments

/-! # Inserting mixed moments at selected coordinates -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


open Schrijver.Angle (H mixed)

theorem marked_moment {p j : ℕ} {a : ℝ} {f : ℝ → ℝ}
    (hT : T ⊆ S)
    (he : ∀ t ∈ interval, cos t ^ (S.card+1) * f t = cos t ^ p * sin t ^ (2*j))
    (hm : mixed p j = H (S.card+1)*a) :
    Avg S (fun x => ∏ i ∈ T, f (x i)) (a^T.card) := by
  let d := fun i => if i ∈ S then S.card+1 else 0
  let r := fun i => if i ∈ T then p else d i
  let s := fun i => if i ∈ T then 2*j else 0
  let w := fun i t => cos t ^ r i * sin t ^ s i
  have hc : ∀ᵐ x ∂box V, trial S x * (∏ i ∈ T, f (x i)) = ∏ i, w i (x i) := by
    filter_upwards [ae_inside V] with x hx
    have hp : trial S x = ∏ i, if i ∈ S then cos (x i) ^ (S.card+1) else 1 := by
      rw [← prod_filter,filter_mem_eq_inter,univ_inter]; rfl
    have hq : (∏ i ∈ T, f (x i)) = ∏ i, if i ∈ T then f (x i) else 1 := by
      rw [← prod_filter,filter_mem_eq_inter,univ_inter]
    rw [hp,hq,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ T
    · simpa only [w,r,s,if_pos hi,if_pos (hT hi)] using he (x i) (hx i)
    · by_cases h : i ∈ S <;> simp [w,r,s,d,hi,h]
  constructor
  · exact (tensor_cos r s).congr (Filter.EventuallyEq.symm hc)
  · rw [integral_congr_ae hc,tensor w]
    have h (i : V) : (∫ t, w i t ∂uniform) =
        (if i ∈ S then H (S.card+1) else 1)*(if i ∈ T then a else 1) := by
      by_cases hi : i ∈ T
      · simp only [w,r,s,if_pos hi,if_pos (hT hi),cos_sin,hm]
      · by_cases hs : i ∈ S <;> simp [w,r,s,d,hi,hs,cos_pow]
    simp_rw [h]
    rw [prod_mul_distrib,← prod_filter,← prod_filter,filter_mem_eq_inter,univ_inter,
      filter_mem_eq_inter,univ_inter,prod_const,prod_const]
    rfl

end Schrijver.Circular

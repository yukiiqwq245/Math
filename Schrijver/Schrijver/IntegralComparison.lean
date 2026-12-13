import Schrijver.FillGaps
import Schrijver.GaussianUpper

/-! # A product comparison with the complete graph -/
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

variable {N D E L : ℝ} {e : ℕ}


theorem J_nonneg (G : SimpleGraph V) (S : Finset V) (i : V) : 0 ≤ J G S i :=
  integral_nonneg fun _ => mass_nonneg G 0 S _

theorem J_complete (ha : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j) (o : V) :
    J G S o = J ⊤ S o := by
  have hh (x : V → ℝ) : form G S x = form ⊤ S x := by
    rw [complete_form]
    exact prod_congr rfl fun e he =>
      if_pos (ha _ (mem_web he).1 _ (mem_web he).2.1 (mem_web he).2.2)
  rw [J,J]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by rw [head_eq,head_eq,hh])

omit [Fintype V] in
theorem bill_complete (ha : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j) (l : ℝ) :
    graphBill G S l = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have he : lost G S i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hj,hn,h⟩ := lost_mem.mp hj
    exact h (ha _ hi _ hj hn)
  rw [gaps,he,card_empty,Nat.cast_zero,bill_zero]

theorem J_confined {G : SimpleGraph V} (h : Confined G S W) (hl : 0 < l) (hs : l ≤ S.card - (W.card:ℝ))
    (ho : o ∈ S) (hw : o ∉ W) :
    J G S o ≤ exp (graphBill G S l) * J ⊤ S o := by
  by_cases ha : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j
  · rw [J_complete ha,bill_complete ha,exp_zero,one_mul]
  push Not at ha
  obtain ⟨i,hi,j,hj,hn,ha⟩ := ha
  have hio : i ≠ o := ne_of_mem_of_not_mem (h hi hj hn ha) hw
  have hjo : j ≠ o := ne_of_mem_of_not_mem (h hj hi hn.symm (fun he => ha he.symm)) hw
  have hh : Confined (fill G i j) S W := h.increase le_sup_left
  have ht := edge_control h hl hs ho hio hjo hi hj hn.symm ha
  have he := J_confined hh hl hs ho hw
  apply le_of_mul_le_mul_left _ (exp_pos (-(edgeRadius G S i j l)/2))
  rw [← mul_assoc,← exp_add]
  exact (ht.trans he).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by linarith only [bill_fill hl hi hj hn.symm ha])) (J_nonneg _ _ _))
termination_by ∑ k ∈ S, gaps G S k
decreasing_by exact total_fill hi hj hn.symm ha

end Schrijver.Circular

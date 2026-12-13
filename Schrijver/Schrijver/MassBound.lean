import Schrijver.TotalMean

/-! # Measurability and bounds for the short-arc integrand -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {c : ℝ}

omit [Fintype V] in
theorem short_open (S : Finset V) : IsOpen {x : V → ℝ | short S x} := by
  simp only [short,Set.ofPred_forall]
  exact isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ =>
    isOpen_lt (by fun_prop) continuous_const

omit [Fintype V] in
theorem arc_continuous (G : SimpleGraph V) (i j : V) :
    Continuous (fun x => arc G x i j) := by
  unfold arc
  split <;> fun_prop

theorem form_continuous (G : SimpleGraph V) (S : Finset V) : Continuous (form G S) :=
  continuous_finsetProd _ fun _ _ => arc_continuous _ _ _

theorem mass_measurable (G : SimpleGraph V) (c : ℝ) (S : Finset V) :
    Measurable (localMass G c S) := by
  unfold localMass
  refine Measurable.ite (short_open S).measurableSet ?_ measurable_const
  exact Measurable.mul (by fun_prop) (form_continuous G S).measurable

theorem mass_bound (G : SimpleGraph V) (hc : 0 ≤ c) (S : Finset V) (x : V → ℝ) :
    |localMass G c S x| ≤ 1 := by
  unfold localMass
  split
  · rw [abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_one₀ (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hc) (sq_nonneg _))) (abs_nonneg _) (form_bound _ _ _)
  · simp

theorem mass_int (G : SimpleGraph V) (hc : 0 ≤ c) (S : Finset V) :
    Integrable (localMass G c S) (box V) :=
  bounded_integral (mass_measurable _ _ _) (fun x _ => mass_bound G hc S x)

end Schrijver.Circular

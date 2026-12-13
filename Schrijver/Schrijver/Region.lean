import Schrijver.MassBound

/-! # Integrating over the real line in a set of coordinates -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


def line : Measure ℝ := (ENNReal.ofReal π)⁻¹ • (volume : Measure ℝ)
instance : SigmaFinite line := by
  have hh := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr pi_pos)
  unfold line
  rw [← ENNReal.coe_toNNReal hh]
  exact MeasureTheory.SMul.sigmaFinite _

theorem line_restrict : line.restrict interval = uniform := by
  rw [line,Measure.restrict_smul,uniform]

def side (S : Finset V) (i : V) : Measure ℝ := if i ∈ S then line else uniform

instance (S : Finset V) (i : V) : SigmaFinite (side S i) := by
  unfold side
  split <;> infer_instance

def region (S : Finset V) : Measure (V → ℝ) := Measure.pi (side S)
instance (S : Finset V) : SigmaFinite (region S) := by unfold region; infer_instance

def cube (S : Finset V) := Set.univ.pi (fun i => if i ∈ S then interval else Set.univ)

omit [Fintype V] in
theorem mem_cube : x ∈ cube S ↔ ∀ i ∈ S, x i ∈ interval := by
  rw [cube,Set.mem_univ_pi]
  constructor
  · intro h i hi
    simpa only [if_pos hi] using h i
  · intro h i
    split
    · exact h _ ‹_›
    · exact Set.mem_univ _

theorem cube_measurable (S : Finset V) : MeasurableSet (cube S) := by
  unfold cube
  refine MeasurableSet.univ_pi fun i => ?_
  split
  · exact measurableSet_Ioo
  · exact MeasurableSet.univ

theorem restrict_region (S : Finset V) : (region S).restrict (cube S) = box V := by
  rw [region,cube,Measure.restrict_pi_pi,box]
  congr 1
  funext i
  by_cases hi : i ∈ S <;> simp [side,hi,line_restrict]

theorem line_integral (f : ℝ → ℝ) : (∫ x, f x ∂line) = (∫ x, f x)/π := by
  rw [line,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal pi_pos.le,
    smul_eq_mul,div_eq_inv_mul]

theorem region_tensor (S : Finset V) (f : V → ℝ → ℝ) :
    (∫ x, ∏ i ∈ S, f i (x i) ∂region S) = ∏ i ∈ S, ∫ x, f i x ∂line := by
  let g := fun i t => if i ∈ S then f i t else 1
  have he (x : V → ℝ) : ∏ i ∈ S, f i (x i) = ∏ i, g i (x i) := by
    simp only [g,← prod_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [he]
  rw [region,integral_fintype_prod_eq_prod (E:=fun _ : V => ℝ) (μ:=side S) g]
  conv_rhs => rw [show S = univ.filter (fun i => i ∈ S) by simp,prod_filter]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [side,g,hi]

end Schrijver.Circular

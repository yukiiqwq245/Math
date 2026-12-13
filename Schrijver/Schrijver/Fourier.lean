import Schrijver.Circle
import Schrijver.CosineNet

/-! # Fourier inversion by local pairings and real trigonometric moments -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}

def box (V : Type) [Fintype V] : Measure (V → ℝ) := Measure.pi fun _ => uniform

instance (V : Type) [Fintype V] : IsProbabilityMeasure (box V) := by unfold box; infer_instance

theorem ae_uniform : ∀ᵐ x ∂uniform, x ∈ interval := by
  unfold uniform
  apply Measure.ae_smul_measure
  exact ae_restrict_mem measurableSet_Ioo

theorem ae_inside (V : Type) [Fintype V] :
    ∀ᵐ x ∂box V, ∀ i, x i ∈ interval := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : V => uniform) i).quasiMeasurePreserving.ae ae_uniform

theorem tensor (f : V → ℝ → ℝ) :
    (∫ x, ∏ i, f i (x i) ∂box V) = ∏ i, ∫ x, f i x ∂uniform :=
  integral_fintype_prod_eq_prod (E:=fun _ : V => ℝ) (μ:=fun _ => uniform) f

theorem bounded_integral {f : (V → ℝ) → ℝ} (hf : Measurable f) {c : ℝ}
    (h : ∀ x, (∀ i, x i ∈ interval) → |f x| ≤ c) : Integrable f (box V) := by
  apply Integrable.of_bound hf.aestronglyMeasurable c
  filter_upwards [ae_inside V] with x hx
  rw [Real.norm_eq_abs]
  exact h x hx

theorem tensor_cos (s t : V → ℕ) :
    Integrable (fun x => ∏ i, cos (x i) ^ s i * sin (x i) ^ t i) (box V) := by
  apply bounded_integral (c:=1) (by fun_prop)
  intro x _
  rw [Finset.abs_prod]
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro i _
  rw [abs_mul,abs_pow,abs_pow]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)) (by positivity)
    (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _))

theorem integral_monomial (he : EvenDegrees G) {D : Finset (V × V)}
    (hd : D ⊆ inside G univ) :
    (∫ x, monomial G D x ∂box V) =
      (∏ i, Angle.H (deg G i))* wt (deg G) (occ Prod.fst D) := by
  let f := fun i t => cos t ^ (deg G i-occ Prod.fst D i)*sin t ^ occ Prod.fst D i
  rw [show monomial G D = fun x => ∏ i, f i (x i) from rfl,tensor,wt,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => angles_weight (he i) ?_
  exact (occ_mono Prod.fst hd i).trans_eq (at_univ G i)

theorem fourier (he : EvenDegrees G) : (∫ x, kernel G x ∂box V) =
    (∏ i, Angle.H (deg G i)) * F G univ := by
  simp_rw [kernel_poly]
  have hm (D : Finset (V × V)) : Integrable (monomial G D) (box V) :=
    tensor_cos (fun i => deg G i - occ Prod.fst D i) (occ Prod.fst D)
  rw [integral_finsetSum _ (fun D _ => hm D),← graph_mass he,mass,mul_sum]
  exact sum_congr rfl fun _ hd => integral_monomial he (mem_classes.mp hd).1

end Schrijver.Circular

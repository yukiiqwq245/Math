import Schrijver.CircleReplace
import Schrijver.Region

/-! # Refreshing and translating the unpinned coordinates -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


def translate (S : Finset V) (t : ℝ) (x : V → ℝ) (i : V) :=
  if i ∈ S then x i + t else x i

theorem translation_preserving (S : Finset V) (t : ℝ) :
    MeasurePreserving (translate S t) (region S) (region S) := by
  refine measurePreserving_pi (side S) (side S)
    (f:=fun i y => if i ∈ S then y+t else y) ?_
  intro i
  by_cases hi : i ∈ S
  · simp only [side,if_pos hi]
    exact (measurePreserving_add_right (volume : Measure ℝ) t).smul_measure _
  · simp only [if_neg hi]
    exact MeasurePreserving.id _

theorem region_update (hi : i ∈ S) :
    MeasurePreserving (fun p : ℝ × (V → ℝ) => Function.update p.2 i p.1)
      (line.prod (region (S.erase i))) (region S) := by
  refine replacement i line (μ:=side (S.erase i)) (ν:=side S) ?_ ?_ ?_
  · simp [side]
  · simp [side,hi]
  · intro j hj; simp [side,hj]

theorem box_update (i : V) :
    MeasurePreserving (fun p : ℝ × (V → ℝ) => Function.update p.2 i p.1)
      (uniform.prod (box V)) (box V) :=
  replacement i uniform (μ:=fun _ => uniform) (ν:=fun _ => uniform)
    (by simp) rfl (fun _ _ => rfl)

theorem box_slice {f : (V → ℝ) → ℝ} (i : V) (hf : Measurable f)
    (hi : Integrable f (box V)) :
    (∫ x, f x ∂box V) = ∫ t, ∫ x, f (Function.update x i t) ∂box V ∂uniform := by
  rw [← moved_integral (box_update i) hf]
  exact integral_prod _ ((box_update i).integrable_comp_of_integrable hi)

theorem box_refresh {f : (V → ℝ) → ℝ} (i : V) (hf : Measurable f)
    (hi : Integrable f (box V)) :
    (∫ x, f x ∂box V) = ∫ x, ∫ t, f (Function.update x i t) ∂uniform ∂box V := by
  rw [← moved_integral (box_update i) hf]
  exact integral_prod_symm _ ((box_update i).integrable_comp_of_integrable hi)

theorem translation_joint (S : Finset V) :
    MeasurePreserving (fun p : ℝ × (V → ℝ) => (p.1,translate S p.1 p.2))
      (line.prod (region S)) (line.prod (region S)) := by
  refine (MeasurePreserving.id line).skew_product (g:=translate S) ?_
    (Filter.Eventually.of_forall fun t => (translation_preserving S t).map_eq)
  apply measurable_pi_iff.mpr
  intro j
  simp only [Function.uncurry,translate]
  split <;> fun_prop

theorem integrate_shifted {f : (V → ℝ) → ℝ}
    (hi : i ∈ S) (hf : Measurable f) (hg : Integrable f (region S)) :
    (∫ x, f x ∂region S) =
    ∫ x, ∫ t, f (Function.update (translate (S.erase i) t x) i t)
      ∂line ∂region (S.erase i) := by
  have h := (region_update hi).comp (translation_joint (S.erase i))
  rw [← moved_integral h hf]
  exact integral_prod_symm _ (h.integrable_comp_of_integrable hg)

end Schrijver.Circular

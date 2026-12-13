import Schrijver.SplitIntegral

/-! # Fubini for three selected coordinates -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

def refresh (i : V) (f : (V → ℝ) → ℝ) (x : V → ℝ) :=
  ∫ t, f (Function.update x i t) ∂uniform

theorem refresh_int {f : (V → ℝ) → ℝ} (i : V)
    (h : Integrable f (box V)) : Integrable (refresh i f) (box V) :=
  ((box_update i).integrable_comp_of_integrable h).integral_prod_right

theorem refresh_meas {f : (V → ℝ) → ℝ} (i : V)
    (h : Measurable f) : Measurable (refresh i f) :=
  (h.comp (box_update i).measurable).stronglyMeasurable.integral_prod_left'.measurable

def replaceThree (i j k : V) (x : V → ℝ) (u v z : ℝ) :=
  Function.update (Function.update (Function.update x k z) j v) i u

theorem triple_refresh {f : (V → ℝ) → ℝ} (i j k : V)
    (hf : Measurable f) (hi : Integrable f (box V)) :
    (∫ x, f x ∂box V) = ∫ x, ∫ z, ∫ v, ∫ u, f (replaceThree i j k x u v z)
      ∂uniform ∂uniform ∂uniform ∂box V := by
  calc
    _ = ∫ x, refresh i f x ∂box V := box_refresh i hf hi
    _ = ∫ x, refresh j (refresh i f) x ∂box V :=
      box_refresh j (refresh_meas i hf) (refresh_int i hi)
    _ = _ := box_refresh k (refresh_meas j (refresh_meas i hf)) (refresh_int j (refresh_int i hi))

end Schrijver.Circular

import Schrijver.Gap

/-! # Two independent linear combinations of two circular variables -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


def twinBeam (b : ℕ) (p : Prop) (r u v : ℝ) :=
  beam b (u+v-2*r) * gapWeight b p (u-v)

theorem beam_nn (b : ℕ) (x : ℝ) : 0 ≤ beam b x := pow_nonneg (abs_nonneg _) _

theorem beam_le (b : ℕ) (x : ℝ) : beam b x ≤ 1 :=
  pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)

theorem twin_nn (b : ℕ) (p : Prop) (r u v : ℝ) : 0 ≤ twinBeam b p r u v :=
  mul_nonneg (beam_nn _ _) (gapWeight_nn _ _ _)

theorem twin_le (b : ℕ) (p : Prop) (r u v : ℝ) : twinBeam b p r u v ≤ 1 :=
  mul_le_one₀ (beam_le _ _) (gapWeight_nn _ _ _) (gapWeight_le _ _ _)

theorem twin_shift (b : ℕ) (p : Prop) (r v : ℝ) :
    (∫ u, twinBeam b p r u v ∂uniform) =
    ∫ t, beam b (2*v+(t-2*r)) * gapWeight b p t ∂uniform := by
  have hh : Function.Periodic (fun u => twinBeam b p r u v) π := by
    intro u
    simp only [twinBeam,show u+π+v-2*r = (u+v-2*r)+π by ring,
      show u+π-v = (u-v)+π by ring,beam_periodic b _,gapWeight_period b p _]
  rw [← rotate hh v]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [twinBeam,add_sub_cancel_right,show t+v+v-2*r = 2*v+(t-2*r) by ring]

theorem twin_integral (b : ℕ) (p : Prop) (r : ℝ) :
    (∫ v, ∫ u, twinBeam b p r u v ∂uniform ∂uniform) =
    Angle.H b * ∫ t, gapWeight b p t ∂uniform := by
  let f := fun z : ℝ × ℝ => beam b (2*z.1+(z.2-2*r)) * gapWeight b p z.2
  have hc : Continuous f := by
    unfold f
    exact Continuous.mul (by unfold beam; fun_prop) ((gapWeight_cont b p).comp continuous_snd)
  have hh : Integrable f (uniform.prod uniform) := by
    apply Integrable.of_bound hc.aestronglyMeasurable 1
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ f z from mul_nonneg (beam_nn _ _) (gapWeight_nn _ _ _))]
    exact mul_le_one₀ (beam_le _ _) (gapWeight_nn _ _ _) (gapWeight_le _ _ _)
  have h (t : ℝ) :
      (∫ v, f (v,t) ∂uniform) = Angle.H b * gapWeight b p t := by
    simp only [f,beam,integral_mul_const,beam_double]
  simp_rw [twin_shift]
  rw [← integral_prod f hh,integral_prod_symm f hh]
  simp_rw [h,integral_const_mul]

end Schrijver.Circular

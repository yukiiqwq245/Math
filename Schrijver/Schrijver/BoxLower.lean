import Mathlib.MeasureTheory.Measure.Haar.Unique
import Schrijver.MassBound

/-! # Integrating the polynomial bound against all independent signs -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


theorem moved_integral {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hf : MeasurePreserving f μ ν) (hg : Measurable g) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq,integral_map hf.aemeasurable hg.aestronglyMeasurable]

theorem uniform_neg : MeasurePreserving (fun x : ℝ => -x) uniform uniform := by
  suffices h : MeasurePreserving Neg.neg (volume.restrict interval) (volume.restrict interval) from
    h.smul_measure _
  have hr : (Neg.neg : ℝ → ℝ) ⁻¹' interval = interval := by
    ext t
    change -t ∈ interval ↔ t ∈ interval
    simp only [interval,Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  refine ⟨measurable_neg,?_⟩
  have h := Measure.restrict_map (μ:=volume) measurable_neg
    (show MeasurableSet interval from measurableSet_Ioo)
  rw [hr,(Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq] at h
  exact h.symm

theorem pm_preserving (σ : V → Bool) : MeasurePreserving (pm σ) (box V) (box V) := by
  refine measurePreserving_pi (fun _ : V => uniform) (fun _ => uniform)
    (f:=fun i x => if σ i then x else -x) ?_
  intro i
  cases σ i
  · exact uniform_neg
  · exact MeasurePreserving.id _

theorem integral_lower {t c : ℝ} (hl : 1/2 ≤ c) (hc : c ≤ 1) (ht : 0 ≤ t)
    (hm : 7 ≤ S.card) :
    normalizer S * (exp t * (1 + meanGain S.card c - t)) ≤
      ∫ x, localMass ⊤ c S x ∂box V := by
  have hi (σ : V → Bool) : Integrable (fun x => localMass ⊤ c S (pm σ x)) (box V) :=
    (pm_preserving σ).integrable_comp_of_integrable (mass_int ⊤ (by linarith) S)
  have ha := tangent_avg c t hm
  have hh := integral_mono_ae (ha.int.const_mul (choices V))
    (integrable_finsetSum univ (fun σ _ => hi σ)) (by
      filter_upwards [ae_inside V] with x hx
      simpa only [mul_assoc] using
        sign_tangent (S:=S) hl hc ht (fun i _ => hx i))
  rw [integral_const_mul,ha.value,integral_finsetSum _ (fun σ _ => hi σ)] at hh
  have hv (σ : V → Bool) :
      (∫ x, localMass ⊤ c S (pm σ x) ∂box V) = ∫ x, localMass ⊤ c S x ∂box V :=
    moved_integral (pm_preserving σ) (mass_measurable _ _ _)
  simp_rw [hv] at hh
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  exact le_of_mul_le_mul_left hh (choices_pos V)

end Schrijver.Circular

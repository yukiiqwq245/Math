import Schrijver.AdjustedMass
import Schrijver.SplitIntegral

/-! # Disintegrating the pinned integral by the new edge -/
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


theorem shift_strip (G : SimpleGraph V) (ho : o ∈ S) (hi : i ∈ S) (hj : j ∈ S)
    (hio : i ≠ o) (hji : j ≠ i) (hjo : j ≠ o) (x : V → ℝ) :
    (∫ t, headMass G S o (Function.update x i t) ∂uniform) =
    ∫ t, stripMass G S o i j t x ∂uniform := by
  let f := fun t => headMass G S o (Function.update x i t)
  have hf : Measurable f := (mass_measurable G 0 S).comp
    (f:=fun t => Function.update (Function.update x i t) o 0) (by fun_prop)
  have hn (t : ℝ) (ht : t ∉ interval) : f t = 0 := by
    apply head_zero G ho
    intro h
    exact ht (by simpa only [Function.update_self] using mem_cube.mp h i (mem_erase.mpr ⟨hio,hi⟩))
  have he (t : ℝ) : stripMass G S o i j t x = f (x j+t) := by
    unfold stripMass place f headMass
    rw [Function.update_comm hio]
  have hs : MeasurePreserving (fun t => x j+t) line line :=
    (measurePreserving_add_left (volume : Measure ℝ) (x j)).smul_measure _
  rw [← line_restrict,setIntegral_eq_integral_of_forall_compl_eq_zero hn,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => strip_out G hi hj hji hjo ht x)]
  simp_rw [he]
  exact (moved_integral hs hf).symm

theorem strip_formula (G : SimpleGraph V) (ho : o ∈ S) (hi : i ∈ S) (hj : j ∈ S)
    (hio : i ≠ o) (hji : j ≠ i) (hjo : j ≠ o) :
    J G S o = ∫ t, marginal (stripMass G S o i j) t ∂uniform := by
  have hm : Measurable (headMass G S o) :=
    (mass_measurable G 0 S).comp (f:=fun x => Function.update x o 0) (by fun_prop)
  rw [J,box_refresh i hm (head_integrable G S o)]
  simp_rw [shift_strip G ho hi hj hio hji hjo]
  exact (integral_integral_swap (f:=stripMass G S o i j) (strip_int G S o i j)).symm

theorem strip_normal (G : SimpleGraph V) (S : Finset V) (o i j : V) (r t : ℝ) :
    marginal (stripMass G S o i j) t = normal r t * marginal (adjusted G S o i j r) t := by
  unfold marginal adjusted normal
  rw [integral_const_mul,← mul_assoc,← exp_add,neg_mul,neg_add_cancel,exp_zero,one_mul]

end Schrijver.Circular

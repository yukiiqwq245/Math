import Schrijver.EdgeEnergy
import Schrijver.CosineCompare
import Schrijver.CenterFormula

/-! # The pinned density as a family in one edge difference -/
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


def place (o i j : V) (t : ℝ) (x : V → ℝ) :=
  Function.update (Function.update x o 0) i (x j+t)

def stripMass (G : SimpleGraph V) (S : Finset V) (o i j : V) (t : ℝ) (x : V → ℝ) :=
  localMass G 0 S (place o i j t x)

def adjusted (G : SimpleGraph V) (S : Finset V) (o i j : V) (r t : ℝ) (x : V → ℝ) :=
  exp (1/(2*r)*t^2) * stripMass G S o i j t x

omit [Fintype V] in
theorem place_gap (hji : j ≠ i) (hjo : j ≠ o) (t : ℝ) (x : V → ℝ) :
    place o i j t x i - place o i j t x j = t := by
  simp [place,hji,hjo]

omit [Fintype V] in
theorem place_blend (o i j : V) (s t a b : ℝ) (x y : V → ℝ) :
    place o i j (a*s+b*t) (blend a b x y) =
      blend a b (place o i j s x) (place o i j t y) := by
  rw [place,place,place,blend_update,blend_update]
  simp only [mul_zero,add_zero]
  congr 1
  unfold blend; ring

omit [Fintype V] in
theorem place_neg (o i j : V) (t : ℝ) (x : V → ℝ) : place o i j (-t) (-x) = -place o i j t x := by
  funext k
  by_cases h : k = i
  · subst k; simp [place,add_comm]
  by_cases h' : k = o
  · subst k; simp [place,h]
  simp [place,h,h']

theorem strip_eq (G : SimpleGraph V) (S : Finset V) (o i j : V) (t : ℝ) (x : V → ℝ) :
    stripMass G S o i j t x = if short S (place o i j t x) then
      form G S (place o i j t x) else 0 := by simp [stripMass,localMass]

theorem strip_out (G : SimpleGraph V) (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i)
    (hjo : j ≠ o) (ht : t ∉ interval) (x : V → ℝ) : stripMass G S o i j t x = 0 := by
  rw [strip_eq,if_neg]
  intro h
  apply ht
  have hh := h _ hi _ hj
  rw [place_gap hji hjo] at hh
  exact abs_lt.mp hh

theorem adjusted_even (G : SimpleGraph V) (S : Finset V) (o i j : V) (r t : ℝ) (x : V → ℝ) :
    adjusted G S o i j r (-t) (-x) = adjusted G S o i j r t x := by
  have hf (x : V → ℝ) : form G S (-x) = form G S x := by
    rw [form_edges,form_edges]
    exact prod_congr rfl fun e _ => by rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,← neg_sub,cos_neg]
  have hs (x : V → ℝ) : short S (-x) ↔ short S x := by
    simp only [short,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
  rw [adjusted,adjusted,strip_eq,strip_eq,neg_sq,place_neg,hf,hs]

theorem strip_meas (G : SimpleGraph V) (S : Finset V) (o i j : V) :
    Measurable (fun p : ℝ × (V → ℝ) => stripMass G S o i j p.1 p.2) :=
  (mass_measurable G 0 S).comp (g:=localMass G 0 S)
    (f:=fun p : ℝ × (V → ℝ) => place o i j p.1 p.2) (by unfold place; fun_prop)

theorem strip_int (G : SimpleGraph V) (S : Finset V) (o i j : V) :
    Integrable (fun p : ℝ × (V → ℝ) => stripMass G S o i j p.1 p.2) (uniform.prod (box V)) :=
  Integrable.of_bound (strip_meas G S o i j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact mass_bound G le_rfl S _)

end Schrijver.Circular

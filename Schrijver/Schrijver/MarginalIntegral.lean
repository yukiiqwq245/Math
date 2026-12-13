import Schrijver.SliceFamily

/-! # Log-concavity of the marginal on a finite box -/
noncomputable section
namespace Schrijver.Marginal
open Real Finset
open scoped Classical

open MeasureTheory
open scoped ENNReal
open Schrijver.Circular

variable {V : Type} {S : Finset V} {i : V}
  {U : ℝ → (V → ℝ) → ℝ} {a b t u v : ℝ} {x y : V → ℝ}

def Uses (U : ℝ → (V → ℝ) → ℝ) (S : Finset V) :=
  ∀ t x y, (∀ i ∈ S, x i = y i) → U t x = U t y

theorem Uses.erase (h : Uses U S) (i : V) :
    Uses (fun t => Circular.refresh i (U t)) (S.erase i) := by
  intro t x y he
  apply integral_congr_ae
  filter_upwards with w
  apply h
  intro j hj
  by_cases hn : j = i
  · subst j; simp
  rw [Function.update_of_ne hn,Function.update_of_ne hn]
  exact he _ (mem_erase.mpr ⟨hn,hj⟩)

variable [Fintype V]

def marginal (U : ℝ → (V → ℝ) → ℝ) (t : ℝ) := ∫ x, U t x ∂box V

theorem Family.int (h : Family U) (t : ℝ) : Integrable (U t) (box V) := by
  obtain ⟨M,hM⟩ := h.bd
  refine bounded_integral (h.meas t) (c:=M) ?_
  intro x _
  rw [abs_of_nonneg (h.nn _ _)]
  exact hM _ _

theorem Family.integrate (h : Family U) (hi : Uses U S) : Slice (marginal U) := by
  induction S using Finset.induction_on generalizing U with
  | empty =>
    have he : marginal U = fun t => U t 0 := by
      ext t
      have hh : U t = fun _ => U t 0 := funext fun x => hi t x _ (by simp)
      rw [marginal,hh,integral_const,probReal_univ,one_smul]
    rw [he]
    intro u v a b ha hb he
    have hh := h.shape u v a b 0 0 ha hb he
    have hz : blend a b (0 : V → ℝ) 0 = 0 := by ext; simp [blend]
    rwa [hz] at hh
  | @insert i S hn ih =>
    have hh := hi.erase i
    rw [erase_insert hn] at hh
    have he : marginal U = marginal (fun t => Circular.refresh i (U t)) :=
      funext fun t => box_refresh i (h.meas t) (h.int t)
    rw [he]
    exact ih (h.refresh i) hh

theorem Family.marginal_concave (h : Family U) : Slice (Schrijver.Marginal.marginal U) :=
  h.integrate (S:=univ) (fun _ _ _ he => congrArg _ (funext fun i => he i (mem_univ _)))

theorem marginal_even (h : Family U) (hs : ∀ t x, U (-t) (-x) = U t x) (t : ℝ) :
    marginal U (-t) = marginal U t := by
  have he : pm (fun _ : V => false) = fun x => -x := by ext; simp [pm]
  have hp := pm_preserving (fun _ : V => false)
  rw [he] at hp
  rw [marginal,← moved_integral hp (h.meas (-t)),marginal]
  simp_rw [hs]

theorem slice_anti (hh : Slice f) (he : ∀ t, f (-t) = f t) (hn : ∀ t, 0 ≤ f t) :
    AntitoneOn f (Set.Ici 0) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with h|h
  · rw [h]
  by_cases hf : 0 < f t
  · have ht' : 0 < t := lt_of_le_of_lt hs h
    let a := (t-s)/(2*t)
    let b := (t+s)/(2*t)
    have ha : 0 < a := div_pos (sub_pos.mpr h) (by positivity)
    have hb : 0 < b := div_pos (add_pos_of_pos_of_nonneg ht' hs) (by positivity)
    have hab : a+b = 1 := by unfold a b; field_simp; ring
    have heq : a*(-t)+b*t = s := by unfold a b; field_simp; ring
    have h1 := hh (-t) t a b ha hb hab
    rw [he t,heq] at h1
    exact blend_lower ha hb hab hf le_rfl le_rfl h1
  · exact (le_of_not_gt hf).trans (hn s)

end Schrijver.Marginal

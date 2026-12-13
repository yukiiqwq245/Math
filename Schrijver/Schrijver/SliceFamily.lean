import Schrijver.OneCoordinate

/-! # Log-concavity under a single coordinate integral -/
noncomputable section
namespace Schrijver.Marginal
open Real Finset
open scoped Classical

open MeasureTheory
open scoped ENNReal
open Schrijver.Circular

variable {V : Type} {S : Finset V} {i : V}
  {U : ℝ → (V → ℝ) → ℝ} {a b t u v : ℝ} {x y : V → ℝ}

def blend (a b : ℝ) (x y : V → ℝ) := fun i => a*x i+b*y i

def Interpolates (U : ℝ → (V → ℝ) → ℝ) :=
  ∀ (s t a b : ℝ) (x y : V → ℝ), 0 < a → 0 < b → a+b = 1 →
    MixBound a b (U s x) (U t y) (U (a*s+b*t) (blend a b x y))

structure Family (U : ℝ → (V → ℝ) → ℝ) : Prop where
  meas : ∀ t, Measurable (U t)
  nn : ∀ t x, 0 ≤ U t x
  bd : ∃ M, ∀ t x, U t x ≤ M
  shape : Interpolates U

def sectionAt (U : ℝ → (V → ℝ) → ℝ) (i : V) (t : ℝ) (x : V → ℝ) (u : ℝ) :=
  U t (Function.update x i u)

theorem Family.test (h : Family U) (i : V) (t : ℝ) (x : V → ℝ) :
    Test (sectionAt U i t x) := by
  obtain ⟨M,hM⟩ := h.bd
  exact ⟨(h.meas _).comp (by fun_prop),fun _ => h.nn _ _,M,fun _ => hM _ _⟩

theorem blend_update (i : V) (x y : V → ℝ) (a b u v : ℝ) :
    blend a b (Function.update x i u) (Function.update y i v) =
    Function.update (blend a b x y) i (a*u+b*v) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [blend]
  simp [blend,hj]

theorem Family.between (h : Family U) (i : V) (s t : ℝ) (x y : V → ℝ)
    (ha : 0 < a) (hb : 0 < b) (he : a+b = 1) :
    Between a b (sectionAt U i s x) (sectionAt U i t y)
      (sectionAt U i (a*s+b*t) (blend a b x y)) := by
  intro u v
  have hh := h.shape s t a b (Function.update x i u) (Function.update y i v) ha hb he
  rwa [blend_update] at hh

theorem Family.slice (h : Family U) (i : V) (t : ℝ) (x : V → ℝ) :
    Slice (sectionAt U i t x) := by
  intro u v a b ha hb he
  have hh := h.between i t t x x ha hb he u v
  have hs : blend a b x x = x := by
    funext j
    rw [blend,← add_mul,he,one_mul]
  rwa [hs,← add_mul,he,one_mul] at hh

theorem Family.refresh [Fintype V] (h : Family U) (i : V) :
    Family (fun t => Circular.refresh i (U t)) := by
  constructor
  · intro t; exact refresh_meas i (h.meas t)
  · intro t x; exact integral_nonneg fun _ => h.nn t _
  · obtain ⟨M,hM⟩ := h.bd
    refine ⟨M,fun t x => ?_⟩
    have hh := integral_mono (h.test i t x).int (integrable_const M) (fun _ => hM t _)
    simpa only [integral_const,probReal_univ,one_smul,Circular.refresh,sectionAt] using hh
  intro s t a b x y ha hb he
  exact one_coordinate (h.test i s x) (h.test i t y)
    (h.test i _ _) (h.slice i _ _) ha hb he (h.between i s t x y ha hb he)

end Schrijver.Marginal

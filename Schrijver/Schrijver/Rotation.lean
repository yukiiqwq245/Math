import Schrijver.TurnIntegral

/-! # Pinning a half-angle by periodicity and coordinate refresh -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {f : (V → ℝ) → ℝ}

def Periods (f : (V → ℝ) → ℝ) : Prop :=
  ∀ i x t, f (Function.update x i (t+π)) = f (Function.update x i t)

structure CircleFun (f : (V → ℝ) → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, |f x| ≤ 1
  periods : Periods f

theorem CircleFun.int (h : CircleFun f) : Integrable f (box V) :=
  bounded_integral h.meas (fun x _ => h.bound x)

omit [Fintype V] in
theorem CircleFun.pin (h : CircleFun f) (i : V) (t : ℝ) :
    CircleFun (fun x => f (Function.update x i t)) := by
  refine ⟨h.meas.comp (by fun_prop),fun _ => h.bound _,?_⟩
  intro j x u
  by_cases he : j = i
  · subst j
    simp
  dsimp only
  rw [Function.update_comm he,Function.update_comm he]
  exact h.periods _ _ _

theorem CircleFun.turn (h : CircleFun f) (S : Finset V) (t : ℝ) :
    CircleFun (fun x => f (translate S t x)) := by
  refine ⟨h.meas.comp (translation_preserving S t).measurable,fun _ => h.bound _,?_⟩
  intro i x u
  have hb (w : ℝ) : translate S t (Function.update x i w) =
      Function.update (translate S t x) i (w + if i ∈ S then t else 0) := by
    ext j
    by_cases he : j = i
    · subst j
      by_cases hx : i ∈ S <;> simp [translate,hx]
    · simp [translate,he]
  dsimp only
  rw [hb,hb,add_right_comm u π]
  exact h.periods _ _ _

theorem turn_one (h : CircleFun f) (i : V) (t : ℝ) :
    (∫ x, f (translate {i} t x) ∂box V) = ∫ x, f x ∂box V := by
  have ht := h.turn {i} t
  rw [box_refresh i ht.meas ht.int,box_refresh i h.meas h.int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hb (w : ℝ) :
      translate {i} t (Function.update x i w) = Function.update x i (w+t) := by
    ext j
    by_cases he : j = i
    · subst j; simp [translate]
    simp [translate,he]
  simp_rw [hb]
  exact rotate (f:=fun y => f (Function.update x i y)) (h.periods i x) t

theorem turn_all (h : CircleFun f) (S : Finset V) (t : ℝ) :
    (∫ x, f (translate S t x) ∂box V) = ∫ x, f x ∂box V := by
  induction S using Finset.induction_on with
  | empty => simp only [show translate (∅ : Finset V) t = id by ext; simp [translate],id_eq]
  | @insert i S hi ih =>
    have he (x : V → ℝ) : translate (insert i S) t x = translate S t (translate {i} t x) := by
      ext j
      by_cases hj : j = i
      · subst j; simp [translate,hi]
      simp [translate,hj]
    simp_rw [he]
    exact (turn_one (h.turn S t) i t).trans ih

theorem pin_integral (h : CircleFun f) (i : V)
    (ht : ∀ x t, f (fun j => x j+t) = f x) :
    (∫ x, f x ∂box V) = ∫ x, f (Function.update x i 0) ∂box V := by
  rw [box_slice i h.meas h.int]
  have he (x : V → ℝ) (t : ℝ) :
      f (Function.update (translate univ t x) i t) = f (Function.update x i 0) := by
    rw [← ht (Function.update x i 0) t]
    congr 1
    ext j
    by_cases hj : j = i
    · subst j; simp
    simp [translate,hj]
  have he' (t : ℝ) :
      (∫ x, f (Function.update x i t) ∂box V) = ∫ x, f (Function.update x i 0) ∂box V := by
    rw [← turn_all (h.pin i t) univ t]
    simp_rw [he]
  simp_rw [he']
  simp

end Schrijver.Circular

import Schrijver.PeriodForm

/-! # Triangles that obstruct a common short arc -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

def tri (x : V → ℝ) (i j k : V) :=
  cos (x i-x j) * cos (x i-x k) * cos (x j-x k)

omit [Fintype V] in
theorem tri_comm (x : V → ℝ) (i j k : V) : tri x i j k = tri x j i k := by
  rw [tri,tri,← neg_sub (x j) (x i),cos_neg]
  ring

omit [Fintype V] in
theorem tri_swap (x : V → ℝ) (i j k : V) : tri x i j k = tri x i k j := by
  rw [tri,tri,← neg_sub (x j) (x k),cos_neg]
  ring

omit [Fintype V] in
theorem tri_first (hi : i ≠ j) (hj : i ≠ k) (x : V → ℝ) (t : ℝ) :
    tri (Function.update x i (t+π)) i j k = tri (Function.update x i t) i j k := by
  simp only [tri,Function.update_self,Function.update_of_ne hi.symm,Function.update_of_ne hj.symm,
    add_sub_right_comm t π,cos_add_pi,neg_mul_neg]

omit [Fintype V] in
theorem tri_period (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k) (a : V)
    (x : V → ℝ) (t : ℝ) :
    tri (Function.update x a (t+π)) i j k = tri (Function.update x a t) i j k := by
  by_cases ha : i = a
  · subst a; exact tri_first hi hj x t
  by_cases hb : j = a
  · subst a
    rw [tri_comm _ i,tri_comm (Function.update x j t) i,tri_first hi.symm hk]
  by_cases hc : k = a
  · subst a
    rw [tri_swap _ i,tri_swap (Function.update x k t) i,tri_comm _ i,
      tri_comm (Function.update x k t) i,tri_first hj.symm hk.symm]
  simp [tri,ha,hb,hc]

def dark (G : SimpleGraph V) (S : Finset V) (i j k : V) (x : V → ℝ) :=
  if tri x i j k ≤ 0 then |form G S x| else 0

def part (G : SimpleGraph V) (S : Finset V) (i j k : V) := ∫ x, dark G S i j k x ∂box V

theorem dark_nonneg (G : SimpleGraph V) (S : Finset V) (i j k : V) (x : V → ℝ) :
    0 ≤ dark G S i j k x := by unfold dark; split <;> positivity

theorem dark_circle (G : SimpleGraph V) (S : Finset V)
    (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k) :
    CircleFun (dark G S i j k) := by
  constructor
  · unfold dark
    exact Measurable.ite (measurableSet_le (by unfold tri; fun_prop) measurable_const)
      (form_continuous _ _).abs.measurable measurable_const
  · intro x
    unfold dark
    split
    · rw [abs_abs]; exact form_bound _ _ _
    · simp
  intro a x t
  have hh : |form G S (Function.update x a (t+π))| =
    |form G S (Function.update x a t)| := (absolute_circle G S).periods a x t
  rw [dark,dark,tri_period hi hj hk,hh]

theorem part_pin (G : SimpleGraph V) (S : Finset V)
    (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k) :
    part G S i j k = ∫ x, dark G S i j k (Function.update x i 0) ∂box V := by
  refine pin_integral (dark_circle G S hi hj hk) i ?_
  intro x t
  simp only [dark,tri,add_sub_add_right_eq_sub,
    form_translate (x:=x) (y:=fun j => x j+t) G (t:=t) (fun _ _ => rfl)]
  exact if_congr Iff.rfl rfl rfl

end Schrijver.Circular

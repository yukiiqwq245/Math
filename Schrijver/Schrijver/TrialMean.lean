import Schrijver.Tangent

/-! # Linear identities for the product trial measure -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


open Schrijver.Angle (H)
variable {a b c : ℝ} {f g : (V → ℝ) → ℝ}

def normalizer (S : Finset V) := H (S.card+1)^S.card

structure Avg (S : Finset V) (f : (V → ℝ) → ℝ) (a : ℝ) : Prop where
  int : Integrable (fun x => trial S x * f x) (box V)
  value : (∫ x, trial S x * f x ∂box V) = normalizer S * a

theorem Avg.congr (hf : Avg S f a) (h : ∀ x, f x = g x) (hh : a = b := by rfl) :
    Avg S g b := (funext h : f = g) ▸ hh ▸ hf

theorem Avg.add (hf : Avg S f a) (hg : Avg S g b) :
    Avg S (fun x => f x + g x) (a+b) := by
  constructor
  · simp_rw [mul_add]
    exact hf.int.add hg.int
  · simp_rw [mul_add]
    rw [integral_add hf.int hg.int,hf.value,hg.value]

theorem Avg.sub (hf : Avg S f a) (hg : Avg S g b) :
    Avg S (fun x => f x - g x) (a-b) := by
  constructor
  · simp_rw [mul_sub]
    exact hf.int.sub hg.int
  · simp_rw [mul_sub]
    rw [integral_sub hf.int hg.int,hf.value,hg.value]

theorem Avg.scale (c : ℝ) (hf : Avg S f a) :
    Avg S (fun x => c * f x) (c*a) := by
  constructor
  · simp_rw [mul_left_comm _ c]
    exact hf.int.const_mul c
  · simp_rw [mul_left_comm _ c]
    rw [integral_const_mul,hf.value]

theorem avg_sum {ι : Type} {D : Finset ι} {U : ι → (V → ℝ) → ℝ}
    {A : ι → ℝ} (h : ∀ i ∈ D, Avg S (U i) (A i)) :
    Avg S (fun x => ∑ i ∈ D, U i x) (∑ i ∈ D, A i) := by
  constructor
  · simp_rw [mul_sum]
    exact integrable_finsetSum _ (fun i hi => (h i hi).int)
  · simp_rw [mul_sum]
    rw [integral_finsetSum _ (fun i hi => (h i hi).int)]
    exact sum_congr rfl fun i hi => (h i hi).value

theorem avg_const (S : Finset V) (c : ℝ) : Avg S (fun _ => c) c := by
  let d := fun i => if i ∈ S then S.card + 1 else 0
  have he (x : V → ℝ) : trial S x = ∏ i, cos (x i) ^ d i := by
    have hh : trial S x = ∏ i, if i ∈ S then cos (x i) ^ (S.card+1) else 1 := by
      rw [← prod_filter,filter_mem_eq_inter,univ_inter]; rfl
    rw [hh]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [d,hi]
  constructor
  · have ht := tensor_cos (V:=V) d (fun _ => 0)
    simp only [pow_zero,mul_one] at ht
    simp_rw [he]
    exact ht.mul_const c
  · simp_rw [he]
    rw [integral_mul_const,tensor (fun i t => cos t ^ d i)]
    simp_rw [cos_pow]
    simp only [d,apply_ite H,Angle.H_zero,← prod_filter,filter_mem_eq_inter,univ_inter,
      prod_const,normalizer]

end Schrijver.Circular

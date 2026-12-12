import HKV28.Apolar

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

/-! Induction on the set of contracted groups. -/

variable {I A : Type} [Fintype I] [Fintype A] {H : ℂ → Prop}

def mixed (d : I → ℕ) (W : I → PairW ℂ) (k l : I → A → ℕ)
    (s : Finset I) (z u : I → ℂ) (a : A) (i : I) :=
  if i ∈ s then avgK (d i) (W i) (k i a) (l i a)
  else z i ^ k i a * u i ^ l i a

lemma mixed_ne (d : I → ℕ) (W : I → PairW ℂ) (k l : I → A → ℕ)
    (w : A → ℂ) (hk : ∀ i a, k i a ≤ d i) (hl : ∀ i a, l i a ≤ d i)
    (hw : ∀ i, Contract H (W i))
    (h : ∀ z u : I → ℂ, (∀ i, H (z i)) → (∀ i, H (u i)) →
      (∑ a, w a * ∏ i, z i ^ k i a * u i ^ l i a) ≠ 0)
    (s : Finset I) (z u : I → ℂ) (hz : ∀ i, H (z i)) (hu : ∀ i, H (u i)) :
    (∑ a, w a * ∏ i, mixed d W k l s z u a i) ≠ 0 := by
  induction s using Finset.induction_on generalizing z u with
  | empty => simpa [mixed] using h z u hz hu
  | @insert i s hi ih =>
    let b := fun a => w a * ∏ j ∈ univ.erase i, mixed d W k l s z u a j
    have he (x y : ℂ) (hx : H x) (hy : H y) :
        (∑ a, b a * x ^ k i a * y ^ l i a) ≠ 0 := by
      have hh := ih (Function.update z i x) (Function.update u i y)
        (by intro j; by_cases hj : j = i; simpa [hj]; simpa [hj] using hz j)
        (by intro j; by_cases hj : j = i; simpa [hj]; simpa [hj] using hu j)
      refine ne_of_eq_of_ne (sum_congr rfl ?_) hh
      intro a _
      have hb : (∏ j ∈ univ.erase i, mixed d W k l s (Function.update z i x)
          (Function.update u i y) a j) = ∏ j ∈ univ.erase i, mixed d W k l s z u a j := by
        exact prod_congr rfl fun j hj => by simp [mixed,(mem_erase.mp hj).1]
      rw [← prod_erase_mul _ _ (mem_univ i),hb]
      simp [mixed,b,hi,mul_assoc]
    have hc := hw i (d i) b (k i) (l i) (hk i) (hl i) he
    refine ne_of_eq_of_ne (sum_congr rfl ?_) hc
    intro a _
    have hb : (∏ j ∈ univ.erase i, mixed d W k l (insert i s) z u a j) =
        ∏ j ∈ univ.erase i, mixed d W k l s z u a j :=
      prod_congr rfl fun j hj => by simp [mixed,(mem_erase.mp hj).1]
    rw [← prod_erase_mul _ _ (mem_univ i),hb]
    simp [mixed,b,mul_assoc]

lemma avgK_cont (d k l : ℕ) {W : ℝ → PairW ℂ} (h : ∀ a b, Continuous fun t => W t a b) :
    Continuous fun t => avgK d (W t) k l := by
  unfold avgK
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
  exact continuous_const.mul (continuous_finsetProd _ fun i _ => h _ _)

lemma ofReal_soft (t : ℝ) (a b : Bool) :
    (((soft t a b : ℝ)):ℂ) = soft (t:ℂ) a b := by
  unfold soft
  split <;> simp

lemma ofReal_ker (d k l : ℕ) (t : ℝ) :
    ((kernel d t k l : ℝ):ℂ) = kernel d (t:ℂ) k l := by
  rw [kernel_real]
  simp only [kernel,avgK,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_prod,ofReal_soft,show ∀ r : ℝ, algebraMap ℝ ℂ r = (r:ℂ) from fun _ => rfl]
end HKV

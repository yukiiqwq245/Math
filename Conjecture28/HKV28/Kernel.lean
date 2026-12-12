import HKV28.Bits
import Mathlib.Algebra.Algebra.Basic

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

/-! The soft interaction between two grouped counts. Both arguments here
are actual uncomplemented counts; the hard constraint is k+l=d. -/

abbrev PairW (R : Type) := Bool → Bool → R

def avgK {R : Type} [CommSemiring R] [Algebra ℝ R] (d : ℕ) (W : PairW R) (k l : ℕ) :=
  ∑ x : Bits d, ∑ y : Bits d,
    algebraMap ℝ R (mass k x) * algebraMap ℝ R (mass l y) * ∏ i, W (x i) (y i)

def soft {R : Type} [Field R] (t : R) : PairW R :=
  fun b c => if b = c then (1-t)/2 else (1+t)/2

def kernel {R : Type} [Field R] [Algebra ℝ R] (d : ℕ) (t : R) (k l : ℕ) :=
  avgK d (soft t) k l

variable {d k l : ℕ}

lemma mass_pair_sum {d k l : ℕ} (hk : k ≤ d) (hl : l ≤ d) (x : ℝ) :
    (∑ a : Bits d, ∑ b : Bits d, mass k a * mass l b * x) = x := by
  simp only [← sum_mul,← mul_sum,mass_sum hk,mass_sum hl,mul_one,one_mul]

lemma kernel_real (d : ℕ) (t : ℝ) (k l : ℕ) :
    kernel d t k l = ∑ a : Bits d, ∑ b : Bits d,
      mass k a * mass l b * ∏ i, soft t (a i) (b i) := by
  simp [kernel,avgK]

lemma kernel_zero (hk : k ≤ d) (hl : l ≤ d) :
    kernel d (0:ℝ) k l = (1/2:ℝ)^d := by
  rw [kernel_real]
  simpa [soft] using mass_pair_sum hk hl ((1/2:ℝ)^d)

lemma soft_one_prod (x y : Bits d) :
    (∏ i, soft (1:ℝ) (x i) (y i)) = if y = flipBits x then 1 else 0 := by
  split
  · next h =>
    subst y
    apply prod_eq_one
    intro i _
    unfold flipBits soft
    cases x i <;> norm_num
  · next h =>
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext h)
    apply prod_eq_zero (mem_univ i)
    have he : x i = y i := by
      unfold flipBits at hi
      cases hx : x i <;> cases hy : y i <;> simp_all
    simp [soft,he]

lemma mass_on_flip (l : ℕ) (x : Bits d) :
    mass l (flipBits x) = if wt x + l = d then 1 / bin d (wt x) else 0 := by
  have h := wt_flip x
  rw [mass]
  split
  · next he =>
    rw [if_pos (by omega)]
    unfold bin
    rw [Nat.choose_symm_of_eq_add (show d = l + wt x by omega)]
  · next he => rw [if_neg (by omega)]

lemma kernel_one (hk : k ≤ d) (l : ℕ) :
    kernel d (1:ℝ) k l = if k+l = d then 1 / bin d k else 0 := by
  rw [kernel_real]
  simp only [soft_one_prod,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true,mass_on_flip]
  calc
    _ = ∑ x : Bits d, mass k x * (if k+l=d then 1 / bin d k else 0) := by
      apply sum_congr rfl
      intro x _
      by_cases hh : wt x = k
      · rw [hh,mul_ite _ _ _ (0:ℝ),mul_zero]
      · simp [mass_of_ne hh]
    _ = _ := by rw [← sum_mul,mass_sum hk,one_mul]

lemma soft_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (b c) : 0 < soft t b c := by
  unfold soft; split <;> linarith

lemma kernel_pos (hk : k ≤ d) (hl : l ≤ d) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    0 < kernel d t k l := by
  obtain ⟨x,hx⟩ := wt_exists hk
  obtain ⟨y,hy⟩ := wt_exists hl
  rw [kernel_real]
  have han (a b : Bits d) :
      0 ≤ mass k a * mass l b * ∏ i, soft t (a i) (b i) :=
    mul_nonneg (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _))
      (prod_nonneg fun _ _ => (soft_pos h0 h1 _ _).le)
  refine sum_pos' (fun a _ => sum_nonneg fun b _ => han a b) ⟨x,mem_univ x,?_⟩
  refine sum_pos' (fun b _ => han x b) ⟨y,mem_univ y,?_⟩
  rw [mass,if_pos hx,mass,if_pos hy]
  exact mul_pos (mul_pos (one_div_pos.mpr (bin_pos hk)) (one_div_pos.mpr (bin_pos hl)))
    (prod_pos fun _ _ => soft_pos h0 h1 _ _)

lemma kernel_lower (d k l) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    ((1+t)/2)^d * kernel d (1:ℝ) k l ≤ kernel d t k l := by
  rw [kernel_real,kernel_real,mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  rw [mul_left_comm] -- compare individual bit products
  have he : ((1+t)/2)^d = ∏ _ : Fin d, ((1+t)/2) := by simp [div_pow]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mass_nonneg k x) (mass_nonneg l y))
  rw [← prod_mul_distrib]
  apply prod_le_prod
  · intro i _
    unfold soft
    split <;> nlinarith
  · intro i _
    unfold soft
    split <;> nlinarith

end HKV

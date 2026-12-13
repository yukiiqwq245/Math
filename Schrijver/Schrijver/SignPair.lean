import Schrijver.SignMean
import Schrijver.BadPair

/-! # Logarithmic contributions of a pair after averaging the signs -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


omit [Fintype V] in
theorem small_pair (hh : burden x i j ≤ 9/10) :
    0 < 1 + tan (x i)*tan (x j) ∧ 0 < 1 - tan (x i)*tan (x j) := by
  unfold burden at hh
  rw [← mul_pow] at hh
  constructor <;> nlinarith

omit [Fintype V] in
theorem good_cos (hx : x i ∈ interval) (hy : x j ∈ interval) :
    cos (x i - x j) = cos (x i) * cos (x j) * (1 + tan (x i)*tan (x j)) := by
  have h := cos_pos_of_mem_Ioo hx
  have g := cos_pos_of_mem_Ioo hy
  rw [cos_sub,tan_eq_sin_div_cos,tan_eq_sin_div_cos]
  field_simp

omit [Fintype V] in
theorem pm_burden (σ : V → Bool) (x : V → ℝ) (i j : V) :
    burden (pm σ x) i j = burden x i j := by simp only [burden,pm_tan]

theorem pair_log_sum (hne : i ≠ j) (hh : burden x i j ≤ 9/10) :
    (∑ σ : V → Bool, log (1 + tan (pm σ x i)*tan (pm σ x j))) =
      choices V * log (1-burden x i j) / 2 := by
  apply sum_switch i
  intro σ
  rw [pm_here,pm_other hne,tan_neg,neg_mul,← sub_eq_add_neg]
  have hs := small_pair ((pm_burden σ x i j).trans_le hh)
  rw [← log_mul hs.1.ne' hs.2.ne',← pm_burden σ x i j]
  congr 1
  unfold burden
  ring

omit [Fintype V] in
theorem gap_quarter {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval)
    (h : 0 < cos (x - y)) : |x - y| < π/2 := by
  have ht : |x - y| < π := abs_lt.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  by_contra! ha
  have hb := cos_nonneg_of_mem_Icc (x:=π - |x - y|)
    ⟨by linarith [pi_pos],by linarith⟩
  rw [cos_pi_sub,cos_abs] at hb
  linarith

def short (S : Finset V) (x : V → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, |x i - x j| < π/2

def regularAngles (S : Finset V) (x : V → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → burden x i j ≤ 9/10

omit [Fintype V] in
theorem short_cos (h : short S x) (hi : i ∈ S) (hj : j ∈ S) : 0 < cos (x i - x j) :=
  cos_pos_of_mem_Ioo (abs_lt.mp (h i hi j hj))

omit [Fintype V] in
theorem regular_pm (h : regularAngles S x) (σ : V → Bool) : regularAngles S (pm σ x) := by
  intro i hi j hj hn
  exact (pm_burden σ x i j).trans_le (h _ hi _ hj hn)

omit [Fintype V] in
theorem short_regular (hx : ∀ i ∈ S, x i ∈ interval) (h : regularAngles S x) :
    short S x := by
  intro i hi j hj
  by_cases he : i = j
  · rw [he,sub_self,abs_zero]; linarith [pi_pos]
  apply gap_quarter (hx i hi) (hx j hj)
  rw [good_cos (hx i hi) (hx j hj)]
  exact mul_pos (mul_pos (cos_pos_of_mem_Ioo (hx i hi)) (cos_pos_of_mem_Ioo (hx j hj)))
    (small_pair (h i hi j hj he)).1

theorem pair_log_bound (h : regularAngles S x) :
    -(choices V) * (∑ a ∈ web S, penalty (burden x a.1 a.2)) ≤
     ∑ σ : V → Bool, ∑ a ∈ web S, log (1+tan (pm σ x a.1)*tan (pm σ x a.2)) := by
  rw [sum_comm (s:=univ) (t:=web S),mul_sum]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨hi,hj,hne⟩ := mem_web ha
  have ht := h _ hi _ hj hne
  rw [pair_log_sum hne ht,neg_mul,← mul_neg, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (penalty_log (burden_nn _ _ _) ht) (choices_pos V).le

end Schrijver.Circular

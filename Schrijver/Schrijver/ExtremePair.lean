import Schrijver.Dark

/-! # Selecting the extreme pair without an angular change of variables -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

theorem pair_abs {y w t : ℝ} (h : y*w ≤ 0) (ht : |t| ≤ 1) (he : 2*y = t+w) :
    |y| ≤ 1/2 * (|t| * (1 - |w|)) := by
  have hh : |t| = 2*|y| + |w| := by
    apply (sq_eq_sq₀ (abs_nonneg t) (by positivity)).mp
    have ha : |y| * |w| = -(y*w) := by rw [← abs_mul,abs_of_nonpos h]
    rw [add_sq,mul_pow,sq_abs,sq_abs,sq_abs,
      show 2*(2*|y|)*|w| = 4*(|y| * |w|) by ring,ha]
    rw [show t = 2*y-w by linarith only [he]]
    ring
  linarith only [hh,mul_le_mul_of_nonneg_right ht (abs_nonneg w)]

omit [Fintype V] in
theorem extreme_pair (h : tri x i j k ≤ 0) :
    |cos (x i-x k) * cos (x j-x k)| ≤
      1/2*(|cos (x i+x j-2*x k)| * (1-|cos (x i-x j)|)) := by
  refine pair_abs ?_ (abs_cos_le_one _) ?_
  · unfold tri at h
    linarith only [h]
  rw [show x i+x j-2*x k = (x i-x k)+(x j-x k) by ring,
    show x i-x j = (x i-x k)-(x j-x k) by ring,cos_add,cos_sub (x i-x k) (x j-x k)]
  ring

omit [Fintype V] in
theorem extreme_half (h : tri x i j k ≤ 0) :
    |cos (x i-x k) * cos (x j-x k)| ≤ 1/2 := by
  refine (extreme_pair h).trans ?_
  exact mul_le_of_le_one_right (by norm_num) (mul_le_one₀ (abs_cos_le_one _)
    (sub_nonneg.mpr (abs_cos_le_one _)) (sub_le_self _ (abs_nonneg _)))

omit [Fintype V] in
theorem tri_last (x : V → ℝ) (i j k : V) : tri x i j k = tri x j k i := by
  rw [tri_comm _ i j,tri_swap _ j i]

omit [Fintype V] in
theorem extreme_exists (l : V) (h : tri x i j k ≤ 0) :
    tri x i j l ≤ 0 ∨ tri x j k l ≤ 0 ∨ tri x k i l ≤ 0 := by
  by_contra! hh
  have ht := mul_pos (mul_pos hh.1 hh.2.1) hh.2.2
  have he : tri x i j l * tri x j k l * tri x k i l =
      tri x i j k * (cos (x i-x l)*cos (x j-x l)*cos (x k-x l))^2 := by
    unfold tri
    rw [← neg_sub (x i) (x k),cos_neg]
    ring
  rw [he] at ht
  exact ht.not_ge (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))

end Schrijver.Circular

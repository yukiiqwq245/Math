import Schrijver.OpenLog

/-! # Parameters of an open vertex

D is one less than the capacity and j is an ordinary degree.
The capacity parameter may be real for the individual comparisons.
-/
noncomputable section
namespace Schrijver.Open
open Finset Real

def Z (D j : ℝ) := (j-1)/(D*(D+2-j))
def arg (D j : ℝ) := j*Z D j/D
def row (D j : ℝ) := G (arg D j)
def cost (D n z : ℝ) := G (n*z/D) / n

def tot (D : ℝ) (n : ℕ) := ∑ i ∈ range n, row D (i+1)
def pot (D : ℝ) (n : ℕ) := tot D n / (n+1:ℝ)
def step (D : ℝ) (n : ℕ) := pot D n - pot D (n-1)
def avg (D : ℝ) (n : ℕ) := tot D n / ((n:ℝ)*(n+1))
def excess (D : ℝ) (n : ℕ) (z : ℝ) := cost D n z - avg D n

@[simp] theorem Z_one (D : ℝ) : Z D 1 = 0 := by simp [Z]
@[simp] theorem arg_one (D : ℝ) : arg D 1 = 0 := by simp [arg]
@[simp] theorem row_one (D : ℝ) : row D 1 = 0 := by simp [row]
@[simp] theorem tot_zero (D : ℝ) : tot D 0 = 0 := by simp [tot]
@[simp] theorem tot_one (D : ℝ) : tot D 1 = 0 := by simp [tot]

theorem tot_add (D : ℝ) (n : ℕ) : tot D (n+1) = tot D n + row D (n+1) := by
  rw [tot,tot,sum_range_succ]

theorem avg_alt (D : ℝ) (n : ℕ) : avg D n = pot D n / n := by
  unfold avg pot
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem diag (D : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    excess D n (Z D n) = step D n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold excess step cost avg pot
  rw [tot_add,Nat.succ_sub_one,row,arg]
  push_cast
  field_simp
  ring

theorem Z_nn {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) : 0 ≤ Z D j := by
  have hd0 : 0 < D := by linarith
  have hq : 0 < D+2-j := by linarith
  exact div_nonneg (sub_nonneg.mpr hj) (by positivity)

theorem Z_bound {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) :
    Z D j ≤ 1/(D+2-j) := by
  have hd0 : 0 < D := by linarith
  have hq : 0 < D+2-j := by linarith
  unfold Z
  field_simp
  linarith

theorem Z_le_half {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) :
    Z D j ≤ 1/2 := by
  refine (Z_bound hj hd).trans ?_
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem Z_decr {D B j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) (hb : D ≤ B) :
    Z B j ≤ Z D j := by
  have hd0 : 0 < D := by linarith
  have hq : 0 < D+2-j := by linarith
  unfold Z
  apply div_le_div_of_nonneg_left (sub_nonneg.mpr hj) (by positivity)
  exact mul_le_mul hb (by linarith) hq.le (by linarith)

theorem arg_eq (D j : ℝ) : arg D j = j*(j-1)/(D^2*(D+2-j)) := by
  unfold arg Z
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem arg_nn {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) : 0 ≤ arg D j := by
  exact div_nonneg (mul_nonneg (by linarith) (Z_nn hj hd)) (by linarith)

theorem scale_le {D j z : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) (hz : 0 ≤ z) :
    j*z/D ≤ z := by
  rw [div_le_iff₀ (by linarith : 0 < D),mul_comm]
  exact mul_le_mul_of_nonneg_left hd hz

theorem arg_lt {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) : arg D j < 1 :=
  ((scale_le hj hd (Z_nn hj hd)).trans (Z_le_half hj hd)).trans_lt (by norm_num)

theorem arg_inc {D i j : ℝ} (hi : 1 ≤ i) (h : i ≤ j) (hd : j ≤ D) :
    arg D i ≤ arg D j := by
  have hh : 0 < D := by linarith
  have h0 : 0 ≤ i-1 := by linarith
  have hq : 0 < D+2-j := by linarith
  rw [arg_eq,arg_eq]
  have hj0 : 0 ≤ j-1 := by linarith
  have hj1 : 0 ≤ j := by linarith
  gcongr

theorem row_inc {D i j : ℝ} (hi : 1 ≤ i) (h : i ≤ j) (hd : j ≤ D) :
    row D i ≤ row D j := inc (arg_inc hi h hd) (arg_lt (hi.trans h) hd)

theorem row_nn {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) : 0 ≤ row D j :=
  nn (arg_nn hj hd) (arg_lt hj hd)

theorem tot_nonneg {D : ℝ} {n : ℕ} (hd : (n:ℝ) ≤ D) : 0 ≤ tot D n := by
  apply sum_nonneg
  intro i hi
  have h : (i:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hi
  exact row_nn (by simp) (h.trans hd)

theorem pot_nonneg {D : ℝ} {n : ℕ} (hd : (n:ℝ) ≤ D) : 0 ≤ pot D n :=
  div_nonneg (tot_nonneg hd) (by positivity)

end Schrijver.Open

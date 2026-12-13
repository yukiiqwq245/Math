import Schrijver.Harmonic

/-! # Exact sums after factoring out i/(i+1) -/
noncomputable section
namespace Schrijver.Profile
open Harmonic Finset

def X (y i : ℝ) := (2-1/i)*y - (i-1)*y^2
def Xs (D j : ℕ) := X (1/(D:ℝ)) ((j:ℝ)+1)
def SX (D : ℕ) := ∑ j ∈ range D, Xs D j
def SQ (D : ℕ) := ∑ j ∈ range D, Xs D j ^ 2

theorem linear_sum (D : ℕ) :
    (∑ j ∈ range D, (j:ℝ)) = D*((D:ℝ)-1)/2 := by
  induction D with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem squares (D : ℕ) :
    (∑ j ∈ range D, (j:ℝ)^2) = D*((D:ℝ)-1)*(2*D-1)/6 := by
  induction D with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem SX_eq {D : ℕ} (hd : 0 < (D:ℝ)) :
    SX D = 3/2+(1/2-H D)*(1/(D:ℝ)) := by
  let y := 1/(D:ℝ)
  have he (j : ℕ) : Xs D j = 2*y-y*(1/((j:ℝ)+1))-y^2*j := by
    unfold Xs X
    rw [add_sub_cancel_right]
    unfold y
    ring
  unfold SX
  simp only [he,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,linear_sum]
  rw [← H]
  unfold y
  field_simp
  ring

theorem square (y j : ℝ) (hj : 0 ≤ j) :
    X y (j+1)^2 = y^2*(4-4*(1/(j+1))+1/(j+1)^2) -
      2*y^3*(2*j-1+1/(j+1)) + y^4*j^2 := by
  unfold X
  field_simp
  ring

theorem SQ_eq {D : ℕ} (hd : 0 < (D:ℝ)) :
    SQ D = 7/3*(1/(D:ℝ))+(7/2-4*H D+Q D)*(1/(D:ℝ))^2+
      (1/6-2*H D)*(1/(D:ℝ))^3 := by
  unfold SQ Xs
  simp only [square _ _ (Nat.cast_nonneg _),sum_add_distrib,sum_sub_distrib,← mul_sum,
    sum_const,card_range,nsmul_eq_mul,linear_sum,squares]
  rw [← H,← Q]
  field_simp
  ring

theorem X_interval {D i : ℝ} (hi : 1 ≤ i) (hd : i ≤ D) :
    0 ≤ X (1/D) i ∧ X (1/D) i ≤ (1/D)*(2-i*(1/D)) := by
  have hi0 : 0 < i := by linarith
  have hd0 : 0 < D := by linarith
  unfold X
  constructor
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (by linarith : 0 ≤ 2*i-1)]
  · field_simp
    linarith

theorem Xs_interval {D j : ℕ} (hj : j ∈ range D) :
    0 ≤ Xs D j ∧ Xs D j ≤ (1/(D:ℝ))*(2-((j:ℝ)+1)*(1/D)) :=
  X_interval (by simp) (by exact_mod_cast mem_range.mp hj)

end Schrijver.Profile

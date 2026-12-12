import HKV28.Grouped
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

/-!
Huang–Kashyap–Vontobel, arXiv:2306.02280, Conjecture 28.
The form without division holds even when the positive support has no perfect matching.
The coefficientwise theorem uses the expansions 'expansion' and 'expand_product'.
-/

variable {n r s : ℕ} (A : Sq n ℝ)

/-- Every table of row and column sum r+s, with no restriction on its support. -/
theorem coefficientwise (C : Table n (r+s)) :
    coeff (r+s) C.val ≤ conv r s C :=
  coefficient_of_hard C (grouped (Model.G r s C) (Model.sound r s C) (Model.calibrated r s C))

/-- The expected permanent of a uniform lift is submultiplicative in its degree. -/
theorem conjecture28 (hA : ∀ i j, 0 ≤ A i j) : F (r+s) A ≤ F r A * F s A :=
  F_le_mul_of_coeff A hA coefficientwise

lemma F_nonneg (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) : 0 ≤ F m A := by
  rw [expansion]
  exact sum_nonneg fun C _ => mul_nonneg (coeff_pos _ _).le
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => pow_nonneg (hA _ _) _)

/-- Degree-m Bethe permanent, expressed directly in terms of the finite uniform average. -/
def permB (m : ℕ) (B : Sq n ℝ) := (F m B) ^ (m:ℝ)⁻¹

theorem permB_pow (hA : ∀ i j, 0 ≤ A i j) {m : ℕ} (hm : 0 < m) :
    permB m A ^ m = F m A :=
  Real.rpow_inv_natCast_pow (F_nonneg A hA m) hm.ne'

theorem conjecture28_powers (hA : ∀ i j, 0 ≤ A i j) (hr : 0 < r) (hs : 0 < s) :
    permB (r+s) A ^ (r+s) ≤ permB r A ^ r * permB s A ^ s := by
  rw [permB_pow A hA (Nat.add_pos_left hr s),permB_pow A hA hr,permB_pow A hA hs]
  exact conjecture28 A hA

/-- Literal ratio in Conjecture 28 when its denominator is positive. -/
theorem conjecture28_ratio (hA : ∀ i j, 0 ≤ A i j) (hr : 0 < r) (hs : 0 < s)
    (hd : 0 < permB (r+s) A ^ (r+s)) :
    1 ≤ (permB r A ^ r * permB s A ^ s) / permB (r+s) A ^ (r+s) :=
  (one_le_div hd).mpr (conjecture28_powers A hA hr hs)

theorem F_pos (hA : ∀ i j, 0 ≤ A i j) (m : ℕ)
    (hp : ∃ σ : Perm (Fin n), ∀ i, 0 < A i (σ i)) : 0 < F m A := by
  obtain ⟨σ,hσ⟩ := hp
  have hn (π : Dials n m) (ρ : Perm (Point n m)) :
      0 ≤ ∏ i, (blockLift A π) (ρ i) i := by
    apply prod_nonneg
    intro x _
    simp only [blockLift,Matrix.of_apply]
    split
    · exact hA _ _
    · exact le_rfl
  unfold F
  apply div_pos _ (Nat.cast_pos.mpr Fintype.card_pos)
  simp only [Matrix.permanent]
  apply sum_pos'
  · exact fun π _ => sum_nonneg (fun ρ _ => hn π ρ)
  let π : Dials n m := fun _ _ => Equiv.refl _
  refine ⟨π,mem_univ _,sum_pos' (fun ρ _ => hn π ρ) ?_⟩
  refine ⟨Equiv.prodCongr σ.symm (Equiv.refl (Fin m)),mem_univ _,?_⟩
  apply prod_pos
  rintro ⟨x,y⟩ _
  simpa [π,blockLift] using hσ (σ.symm x)

theorem conjecture28_on_support (hA : ∀ i j, 0 ≤ A i j) (hr : 0 < r) (hs : 0 < s)
    (hp : ∃ σ : Perm (Fin n), ∀ i, 0 < A i (σ i)) :
    1 ≤ (permB r A ^ r * permB s A ^ s) / permB (r+s) A ^ (r+s) := by
  apply conjecture28_ratio A hA hr hs
  rw [permB_pow A hA (Nat.add_pos_left hr s)]
  exact F_pos A hA _ hp

end HKV

#print axioms HKV.grouped
#print axioms HKV.coefficientwise
#print axioms HKV.conjecture28
#print axioms HKV.conjecture28_powers
#print axioms HKV.conjecture28_ratio
#print axioms HKV.conjecture28_on_support

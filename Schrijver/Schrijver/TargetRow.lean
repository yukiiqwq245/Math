import Schrijver.FreeReserve

/-! # Accounting for arrivals at one vertex -/
noncomputable section
namespace Schrijver.Network
open Real Finset Port
open scoped Classical

variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
  {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}


omit [Fintype V] in
theorem row_rate (hl : 1 ≤ l) {f : A → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ b ∈ atRow g E i, f b ≤ M)
    (hz : (links g E p i j).card ≤ z) :
    (∑ b ∈ atRow g E i, rate l z (g (p b)) j * f b) ≤
      capLink l z * (∑ b ∈ atRow g E i, f b) + l*capLink l z*M := by
  have hh : (∑ b ∈ atRow g E i, rate l z (g (p b)) j * f b) =
      capLink l z * (∑ b ∈ atRow g E i, f b) +
        (capLoop l-capLink l z)*(∑ b ∈ links g E p i j, f b) := by
    rw [links,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    by_cases he : g (p b) = j <;> simp [rate,he]
    ring
  have hu : ∑ b ∈ links g E p i j, f b ≤ (z:ℝ)*M := by
    refine (sum_le_sum (g:=fun _ => M) (fun b hb => hf b (mem_filter.mp hb).1)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) hm
  rw [hh,← cap_balance hl z]
  have he := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (cap_gap hl z))
  linarith only [he]

omit [Fintype V] in
theorem first_rate (hl : 1 ≤ l) {f : A → ℝ} {M a : ℝ} (hm : 0 ≤ M)
    (ha : (l:ℝ)+unitAt j i ≤ a)
    (hf : ∀ b ∈ atRow g E i, 0 ≤ f b ∧ f b ≤ M)
    (hz : i ≠ j → (links g E p i j).card ≤ z) :
    (unitAt j i:ℝ)*M + (∑ b ∈ atRow g E i, rate l z (g (p b)) j * f b) ≤
      rate l z i j * (a*M+∑ b ∈ atRow g E i, f b) := by
  by_cases he : i = j
  · subst j
    simp only [unit_same,Nat.cast_one,one_mul,rate,if_true] at ha ⊢
    have h1 : M ≤ capLoop l * (a*M) := by
      rw [capLoop,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
      exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right ha hm)
    rw [mul_add,mul_sum]
    refine add_le_add h1 (sum_le_sum fun b hb => ?_)
    exact mul_le_mul_of_nonneg_right (rate_le hl z (g (p b)) i) (hf b hb).1
  · have hx := row_rate (f:=f) hl hm (fun _ h => (hf _ h).2) (hz he)
    rw [show rate l z i j = capLink l z from if_neg he,unit_ne (Ne.symm he),Nat.cast_zero,zero_mul,zero_add]
    rw [unit_ne (Ne.symm he),Nat.cast_zero,add_zero] at ha
    linarith only [hx,mul_le_mul_of_nonneg_right ha (mul_nonneg (cap_nonneg l z) hm)]

end Schrijver.Network

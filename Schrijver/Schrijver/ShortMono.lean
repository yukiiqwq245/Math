import Schrijver.ShortTable

/-! # All four-step contributions for even capacities through twelve -/
noncomputable section
namespace Schrijver.Scalar
open Real Finset
open scoped Classical

open _root_.Schrijver.Bound Loop


theorem four_order {a d : ℕ} (ha : 4 ≤ a) (hd : a ≤ d) (hu : d ≤ 12)
    (he : Even a) (he' : Even d) : recovered d 4 ≤ recovered a 4 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : a = d
    · rw [h]
    have h1 : 6 ≤ d ∧ a ≤ d-2 := by
      obtain ⟨l,hl⟩ := he
      obtain ⟨m,hm⟩ := he'
      omega
    exact (short_values h1.1 hu he').1.le.trans
      (ih (d-2) (by omega) h1.2 (by omega) (prev_even (by omega : 4 ≤ d) he').2)

theorem corr_order {a b d : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hd : b ≤ d) :
    corr d b ≤ corr d a := by
  have h1 : (2:ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a:ℝ) ≤ b := by exact_mod_cast hab
  have h3 : (b:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ)<a-1 := by linarith
  have hq : (0:ℝ)<b-1 := by linarith
  have hr : (0:ℝ)<d-1 := by linarith
  unfold corr
  gcongr
  linarith

theorem four_term {a d : ℕ} (hd : 6 ≤ d) (hu : d ≤ 12) (he : Even d)
    (ha : 4 ≤ a) (hl : a ≤ d-2) (ha' : Even a) :
    (alpha d + 1/500)/4 < Q d 4 a := by
  have h1 := four_order ha hl (by omega) ha' (prev_even (by omega : 4 ≤ d) he).2
  have h2 := mul_le_mul_of_nonneg_right (corr_order (by omega : 2 ≤ a) hl (Nat.sub_le d 2))
    (show 0 ≤ savings 4 from sum_nonneg (fun _ _ => by positivity))
  have h3 := (short_values hd hu he).2
  rw [Q] at h3 ⊢
  linarith only [h1,h2,h3]

end Schrijver.Scalar

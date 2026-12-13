import Schrijver.MarkedBound

/-! # A two-sided mass comparison without probability distributions -/
noncomputable section
namespace Schrijver.Rows
open Real Finset
open scoped Classical

variable {V : Type} {S : Finset V} {P : Duo V} {a b : ℕ} {x y : V}

variable {Z : Duo V → ℝ}

theorem shift_algebra {z : ℝ} (h : P ∈ family S a (b+1)) :
    ((a:ℝ)+1)*(S.card-(b:ℝ))*((right P).card * (z / rem a P)) -
        ((b:ℝ)+1)*(S.card-(a:ℝ))*z =
      ((a:ℝ)-b) * ((right P).card*z -
        ((both P).card:ℝ)*(emptyAt S P).card*(z / rem a P)) := by
  rw [right_real h,empty_real h,Nat.cast_succ]
  have hp := (rem_pos h).ne'
  field_simp
  unfold rem
  ring

theorem weighted_lower (hab : b ≤ a) (hx : Exchange S a b Z)
    (hz : Smooth S a (b+1) Z) (hn : ∀ P, 0 ≤ Z P) :
    ((b:ℝ)+1)*(S.card-(a:ℝ))*mass S a (b+1) Z ≤
      ((a:ℝ)+1)*(S.card-(b:ℝ))*mass S (a+1) b Z := by
  rw [spread_sum hab hx,mass,← sub_nonneg,mul_sum,mul_sum,← sum_sub_distrib]
  rw [sum_congr rfl (fun P h => shift_algebra (z:=Z P) h),← mul_sum,sum_sub_distrib]
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hab)) (sub_nonneg.mpr (smooth_bound hz hn))

theorem binomial_step (n a : ℕ) (ha : a ≤ n) :
    ((n.choose (a+1)):ℝ)*((a:ℝ)+1) = n.choose a*((n:ℝ)-a) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n a)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ha,Nat.cast_add,Nat.cast_one] at h
  exact h

theorem spread_ge (hab : b ≤ a) (ha : a < S.card) (hx : Exchange S a b Z)
    (hz : Smooth S a (b+1) Z) (hn : ∀ P, 0 ≤ Z P) :
    (S.card.choose (a+1):ℝ) * S.card.choose b * mass S a (b+1) Z ≤
      (S.card.choose a:ℝ) * S.card.choose (b+1) * mass S (a+1) b Z := by
  have hp : (0:ℝ) < (S.card:ℝ) - b :=
    sub_pos.mpr (by exact_mod_cast hab.trans_lt ha)
  have hu : 0 < ((a:ℝ)+1)*((S.card:ℝ)-b) := by positivity
  have he : ((a:ℝ)+1)*(S.card-(b:ℝ)) *
      ((S.card.choose (a+1):ℝ) * S.card.choose b) =
      ((b:ℝ)+1)*(S.card-(a:ℝ)) * ((S.card.choose a:ℝ) * S.card.choose (b+1)) := by
    linear_combination ((S.card:ℝ)-b)*(S.card.choose b) * binomial_step S.card a ha.le -
      (S.card.choose a)*((S.card:ℝ)-a) * binomial_step S.card b (hab.trans ha.le)
  apply le_of_mul_le_mul_left _ hu
  rw [← mul_assoc _ _ (mass S a _ _),he]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left (weighted_lower hab hx hz hn)
      (show 0 ≤ (S.card.choose a:ℝ)*S.card.choose (b+1) by positivity)

end Schrijver.Rows

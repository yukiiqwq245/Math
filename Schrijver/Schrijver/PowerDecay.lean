import Schrijver.ConfinedSets

/-! # Polynomial losses against dyadic decay -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


open Marginal
variable {k o : V} {a b t r : ℝ}


variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}

variable {N D E L : ℝ} {e : ℕ}

variable {g : ℕ}

variable {b : ℕ} {p : V × V} {A q : ℝ}


theorem cubic_decay (hb : 16 ≤ b) : (b:ℝ)^3 * (1/2)^b ≤ 1/16 := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    refine le_trans ?_ ih
    rw [Nat.cast_succ,pow_succ (1/2:ℝ) b,← mul_assoc,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hh : (16:ℝ) ≤ b := by exact_mod_cast hb
    rw [← sub_nonneg]
    generalize (b:ℝ) = x at *
    obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hh
    ring_nf; positivity

theorem half_decay (hb : 5 ≤ b) : (2*(b:ℝ)+3) * (1/2)^b ≤ 13/32 := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    refine le_trans ?_ ih
    rw [Nat.cast_succ,pow_succ (1/2:ℝ) b,← mul_assoc,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [Nat.cast_nonneg (α:=ℝ) b]

theorem late_decay (hb : 13 ≤ b) (hg : 2*g ≤ b+3) :
    (b:ℝ) * (1/2)^b * 2^g ≤ 13/32 := by
  let w := b-g
  have he : w+g = b := by unfold w; omega
  have hh : b ≤ 2*w+3 := by omega
  have hp : (b:ℝ) ≤ 2*w+3 := by exact_mod_cast hh
  rw [show (1/2:ℝ)^b = (1/2:ℝ)^w*(1/2:ℝ)^g by rw [← pow_add,he],
    ← mul_assoc,mul_assoc _ ((1/2:ℝ)^g),← mul_pow,show (1/2:ℝ)*2 = 1 by norm_num,
    one_pow,mul_one]
  exact (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (1/2:ℝ)^w)).trans
    (half_decay (by omega))

end Schrijver.Circular

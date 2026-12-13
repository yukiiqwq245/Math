import Schrijver.LogMass

/-! # A sufficient bound on the mass outside the common semicircle -/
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

open Scalar


theorem bill_nn (_hn : 0 < N) (he : 0 ≤ E) (hd : 0 < N-E) (hl : 0 < L) :
    0 ≤ bill N E L := by
  have hh : N-E ≤ N := sub_le_self _ he
  unfold bill surcharge
  exact add_nonneg (div_nonneg (sub_nonneg.mpr (log_le_log hd hh)) (by norm_num))
    (mul_nonneg (by positivity) (sub_nonneg.mpr (one_div_le_one_div_of_le hd hh)))

omit [Fintype V] in
theorem graphBill_nn (hs : 0 < S.card) (hl : 0 < L) : 0 ≤ graphBill G S L :=
  sum_nonneg fun _ hi => bill_nn (Nat.cast_pos.mpr hs) (Nat.cast_nonneg _) (diagAt_pos G hi) hl

theorem allowance_lower (hn : 0 < N) : 3/5 ≤ exp (allowance N) := by
  have hh := _root_.Schrijver.Bound.lt_log
    (by decide +kernel : (1:ℚ)/2 < (Box.automatic (5/3)).lo)
  push_cast at hh
  rw [← Real.log_le_log_iff (by norm_num) (exp_pos _),log_exp,
    show (3:ℝ)/5 = (5/3)⁻¹ by norm_num,log_inv,allowance]
  linarith only [hh,show 0 < 1/(8*N) by positivity]

theorem absorb_cost {A B P Y Z : ℝ} (hn : 0 < N) (hs : 0 < Z) (hp : 0 < P)
    (ha : 0 ≤ A) (hg : A + (27/10)/N^2 + log P ≤ B)
    (hf : Z * exp (allowance N) ≤ P)
    (hy : Y ≤ exp A * (P + Z*(3/(100*N^2))) + Z*((31/20)/N^2)) :
    Y < exp B := by
  have ht := exp_le_exp.mpr hg
  rw [exp_add,exp_add,exp_log hp] at ht
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_one_le_exp ((27/10)/N^2)) (exp_pos A).le) hp.le
  refine lt_of_le_of_lt hy (lt_of_lt_of_le ?_ (hh.trans ht))
  have he : 1 ≤ exp A := one_le_exp ha
  have h1 := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (allowance_lower hn) hs.le).trans hf) (exp_pos A).le
  field_simp
  linarith only [h1,mul_le_mul_of_nonneg_right he hs.le,hs]

theorem signed_le_I (G : SimpleGraph V) : signed G ≤ I G univ :=
  integral_mono (bounded_integral (form_continuous G univ).measurable
    (fun x _ => form_bound G univ x))
    (absolute_circle G univ).int fun _ => le_abs_self _

end Schrijver.Circular

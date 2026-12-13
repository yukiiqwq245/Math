import Schrijver.ConfinedSets

/-! # An integral bound from a fixed set of neighbors -/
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


omit [Fintype V] in
theorem avg_star (hs : 0 < T.card) (ht : T ⊆ S) (x : V → ℝ) :
    (∫ t, ∏ j ∈ S, |cos (t-x j)| ∂uniform) ≤ Angle.H T.card := by
  have h1 (t : ℝ) := (mul_le_mul_of_nonneg_left (product_restrict ht
    (f:=fun j => |cos (t-x j)|) (fun _ => abs_nonneg _)
    (fun _ _ _ => abs_cos_le_one _)) (Nat.cast_nonneg (α:=ℝ) T.card)).trans
      (product_average T (fun _ _ => abs_nonneg _))
  have hf : Integrable (fun t => ∏ j ∈ S, |cos (t-x j)|) uniform := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (prod_nonneg fun _ _ => abs_nonneg _)]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => abs_cos_le_one _)
  have hg (j : V) (_ : j ∈ T) : Integrable (fun t => |cos (t-x j)|^T.card) uniform := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact beam_le T.card (t-x j)
  have he := integral_mono (hf.const_mul (T.card:ℝ)) (integrable_finsetSum T hg) h1
  rw [integral_const_mul,integral_finsetSum T hg] at he
  simp_rw [beam_shift,sum_const,nsmul_eq_mul] at he
  exact le_of_mul_le_mul_left he (Nat.cast_pos.mpr hs)

theorem star_delete (hi : i ∈ S) (hs : 0 < T.card) (ht : T ⊆ S) (ha : ∀ j ∈ T, G.Adj i j) :
    I G S ≤ Angle.H T.card * I G (S.erase i) := by
  have ht' : T ⊆ (S.erase i).filter (G.Adj i) := fun j hj => mem_filter.mpr
    ⟨mem_erase.mpr ⟨(ha _ hj).ne.symm,ht hj⟩,ha _ hj⟩
  rw [I,box_refresh i (absolute_circle G S).meas (absolute_circle G S).int,I,← integral_const_mul]
  apply integral_mono (refresh_int i (absolute_circle G S).int)
    ((absolute_circle G (S.erase i)).int.const_mul _)
  intro x
  simp_rw [refresh,form_pin G hi,abs_mul,abs_prod,integral_mul_const]
  exact mul_le_mul_of_nonneg_right (avg_star hs ht' x) (abs_nonneg _)

end Schrijver.Circular

import Schrijver.RayBound
import Schrijver.ProductAverage

/-! # A pointwise bound from all common neighbors -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

def singleCost (G : SimpleGraph V) (S : Finset V) (m : ℕ) (i j k l : V) (x : V → ℝ) :=
  |form G S x| * limit3 G m i j k l x

def combined (G : SimpleGraph V) (S : Finset V) (m : ℕ) (i j k l : V) (x : V → ℝ) :=
  singleCost G S m i j k l x + singleCost G S m j k i l x + singleCost G S m k i j l x

theorem single_nn (G : SimpleGraph V) (S : Finset V) (m : ℕ) (i j k l : V) (x : V → ℝ) :
    0 ≤ singleCost G S m i j k l x := mul_nonneg (abs_nonneg _) (limit3_nn _ _ _ _ _ _ _)

theorem single_identity (G : SimpleGraph V) (S : Finset V) (m : ℕ) (i j k l : V) (x : V → ℝ) :
    singleCost G S m i j k l x =
      ((1/2:ℝ)^m * corner G i j k) * weight3 G S m (G.Adj i j) i j k l x := by
  unfold singleCost limit3 weight3
  ring

theorem combine_nn (G : SimpleGraph V) (S : Finset V) (m : ℕ) (i j k l : V) (x : V → ℝ) :
    0 ≤ combined G S m i j k l x := add_nonneg
      (add_nonneg (single_nn _ _ _ _ _ _ _ _) (single_nn _ _ _ _ _ _ _ _))
      (single_nn _ _ _ _ _ _ _ _)

theorem point_triangle (h : TripleAway S i j k) (ht : T ⊆ S)
    (hc : ∀ l ∈ T, Common G i j k l) (x : V → ℝ) :
    T.card * dark G (insert i (insert j (insert k S))) i j k x ≤
      ∑ l ∈ T, combined G S T.card i j k l x := by
  rw [dark]
  split
  · rename_i hh
    rw [form_three G h]
    have h1 := product_restrict ht (f:=outer3 G x i j k)
      (fun _ => abs_nonneg _) (fun _ _ _ => outer_le _ _ _ _ _ _)
    have h2 := (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) T.card)).trans
      (product_average T (fun _ _ => abs_nonneg _))
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _)
      (show 0 ≤ inner3 G x i j k from abs_nonneg _))).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun l hl => ?_
    rw [mul_assoc,combined,singleCost,singleCost,singleCost,← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (three_limits _ (hc l hl) hh) (abs_nonneg _)
  · rw [mul_zero]
    exact sum_nonneg fun _ _ => combine_nn _ _ _ _ _ _ _ _

end Schrijver.Circular

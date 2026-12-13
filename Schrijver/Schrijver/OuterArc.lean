import Schrijver.Rays
import Schrijver.ExtremePair

/-! # Factoring the internal, crossing and remaining edges -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

def inner3 (G : SimpleGraph V) (x : V → ℝ) (i j k : V) :=
  |arc G x i j * arc G x j k * arc G x k i|

def outer3 (G : SimpleGraph V) (x : V → ℝ) (i j k l : V) :=
  |arc G x i l * arc G x j l * arc G x k l|

def corner (G : SimpleGraph V) (i j k : V) : ℝ :=
  if G.Adj i k ∧ G.Adj j k then 1/2 else 1

omit [Fintype V] in
theorem arc_bound (G : SimpleGraph V) (x : V → ℝ) (i j : V) : |arc G x i j| ≤ 1 := by
  unfold arc
  split
  · exact abs_cos_le_one _
  · simp

omit [Fintype V] in
theorem outer_le (G : SimpleGraph V) (x : V → ℝ) (i j k l : V) :
    outer3 G x i j k l ≤ 1 := by
  rw [outer3,abs_mul,abs_mul]
  exact mul_le_one₀ (mul_le_one₀ (arc_bound _ _ _ _) (abs_nonneg _) (arc_bound _ _ _ _))
    (abs_nonneg _) (arc_bound _ _ _ _)

omit [Fintype V] in
theorem corner_pos (G : SimpleGraph V) (i j k : V) : 0 < corner G i j k := by
  unfold corner
  split <;> norm_num

omit [Fintype V] in
theorem inner_bound (G : SimpleGraph V) (h : tri x i j k ≤ 0) :
    inner3 G x i j k ≤ (if G.Adj i j then |cos (x i-x j)| else 1) * corner G i j k := by
  have hp : |arc G x i k * arc G x j k| ≤ corner G i j k := by
    rw [corner]
    split
    · rename_i he
      rw [arc,if_pos he.1,arc,if_pos he.2]
      exact extreme_half h
    · rw [abs_mul]
      exact mul_le_one₀ (arc_bound _ _ _ _) (abs_nonneg _) (arc_bound _ _ _ _)
  rw [inner3,arc_comm G x k,mul_assoc,mul_comm (arc G x j k),abs_mul]
  have ht : |arc G x i j| = if G.Adj i j then |cos (x i - x j)| else 1 := by
    unfold arc; split <;> simp
  exact mul_le_mul ht.le hp (abs_nonneg _) ((abs_nonneg _).trans_eq ht)

theorem form_three (G : SimpleGraph V) (h : TripleAway S i j k) (x : V → ℝ) :
    |form G (insert i (insert j (insert k S))) x| =
      |form G S x| * inner3 G x i j k * ∏ l ∈ S, outer3 G x i j k l := by
  have hj : j ∉ insert k S := by simp [h.jk,h.fj]
  have hi : i ∉ insert j (insert k S) := by simp [h.ij,h.ik,h.fi]
  rw [form_insert G _ hi,form_insert G _ hj,form_insert G _ h.fk,
    prod_insert hj,prod_insert h.fk,prod_insert h.fk,inner3,arc_comm G x k i]
  unfold outer3
  simp only [← abs_prod,prod_mul_distrib,abs_mul]
  ring

end Schrijver.Circular

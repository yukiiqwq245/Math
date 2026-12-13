import Schrijver.Discount
import Schrijver.Crossing

/-! # The exact closure bound for arbitrary partitions of matched flags -/
noncomputable section
namespace Schrijver.Closure
open Real Finset Port Network Cutset
open scoped Classical

variable {V A : Type} [Fintype V] {g : A → V} {H T K D : Finset A}
  {p : A → A} {b : V → ℕ} {i j : V} {a : A}
open Network


variable {E : Finset A} {f : V → Finset A → ℝ}

def partialRows (g : A → V) (H : Finset A) (b : V → ℕ) :=
  univ.filter fun i => 0 < b i ∧ b i < occ g H i

variable [Fintype A]

theorem closed_bound (hp : Pairs H p) (g : A → V) (b : V → ℕ) :
    ((closed g H b p).card:ℝ) ≤
      (√(1/2))^(partialRows g H b).card * (targets g H b).card := by
  refine (closed_fibres hp g b).trans ?_
  let r := fun i => val p (atRow g H i) (b i)
  have h0 : ∀ i X, 0 ≤ r i X := fun _ _ => Nat.cast_nonneg _
  refine (network_CS (cross_paired hp g) (fun _ ha => (cross_mem.mp ha).2) h0).trans ?_
  have h1 : ∏ i, rowRate (occ g H i) (b i) = √(1/2)^(partialRows g H b).card := by
    simp only [rowRate,prod_ite,prod_const,one_pow,mul_one,partialRows]
  rw [← h1,target_card,Nat.cast_prod,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => sqrt_nonneg _)
  intro i _
  rw [cross_row hp]
  exact row_norm hp.inv (fun a ha => (hp.move a).mpr (Network.mem_row.mp ha).1) (b i)

theorem factor_sum (hp : Pairs H p) (g : A → V) (b : V → ℕ) :
    ∑ K ∈ targets g H b, Cutset.factor (Stable p K) ≤
      (targets g H b).card * ((1+Exterior.decay^(partialRows g H b).card)/2) := by
  have h1 : (√(1/2):ℝ) ≤ Exterior.decay := sqrt_le_iff.mpr ⟨Exterior.dec_pos.le,Exterior.dec_sq⟩
  have h2 := (closed_bound hp g b).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sqrt_nonneg _) h1 _) (Nat.cast_nonneg _))
  have h3 (K : Finset A) : Cutset.factor (Stable p K) =
      1/2 + (if Stable p K then (1:ℝ) else 0)/2 := by
    unfold Cutset.factor
    split <;> norm_num
  simp_rw [h3]
  rw [sum_add_distrib,← sum_div,← sum_div,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  unfold closed at h2
  linarith

end Schrijver.Closure

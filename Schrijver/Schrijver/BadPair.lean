import Schrijver.NodeEstimate
import Schrijver.Web

/-! # One large pair makes the polynomial tangent nonpositive -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {c : ℝ}

def burden (x : V → ℝ) (i j : V) := tan (x i) ^ 2 * tan (x j) ^ 2

def total (c : ℝ) (S : Finset V) (x : V → ℝ) :=
  (∑ i ∈ S, node c (sin (x i)^2)) - ∑ a ∈ web S, penalty (burden x a.1 a.2)

omit [Fintype V] in
theorem burden_nn (x : V → ℝ) (i j : V) : 0 ≤ burden x i j :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

omit [Fintype V] in
theorem burden_comm (x : V → ℝ) (i j : V) : burden x i j = burden x j i := mul_comm _ _

omit [Fintype V] in
theorem paid_node (hc : 1/2 ≤ c) (hb : 9/10 ≤ burden x i j) {k : V}
    (hx : x k ∈ interval) :
    node c (sin (x k)^2) ≤ penalty (burden x i k) + penalty (burden x j k) := by
  have ht : 1 ≤ tan (x i)^2 + tan (x j)^2 := by
    unfold burden at hb
    nlinarith [sq_nonneg (tan (x i)^2 - tan (x j)^2),
      sq_nonneg (tan (x i)),sq_nonneg (tan (x j))]
  refine (node_tan hc hx).trans (le_trans ?_ (add_le_add
    (penalty_lower (burden_nn _ _ _)) (penalty_lower (burden_nn _ _ _))))
  unfold burden
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (tan (x k)))]

theorem bad_insert (hc : 1/2 ≤ c) (hb : 9/10 ≤ burden x i j)
    (hx : ∀ k ∈ S, x k ∈ interval) (hi : i ∉ insert j S) (hj : j ∉ S) :
    total c (insert i (insert j S)) x ≤ -1 := by
  have hh := sum_le_sum (s:=S) fun k hk => paid_node hc hb (hx k hk)
  rw [sum_add_distrib] at hh
  have hp (a : V × V) : 0 ≤ penalty (burden x a.1 a.2) :=
    (div_nonneg (burden_nn _ _ _) zero_le_two).trans (penalty_lower (burden_nn _ _ _))
  have he := sum_nonneg (s:=web S) (fun a _ => hp a)
  have hs := fun a b => congrArg penalty (burden_comm x a b)
  rw [total,sum_insert hi,sum_insert hj,
    sum_web_insert hi (fun i j => penalty (burden x i j)) hs,
    sum_web_insert hj (fun i j => penalty (burden x i j)) hs,sum_insert hj]
  linarith only [hh,he,penalty_big hb,node_small hc (x i),node_small hc (x j)]

theorem bad_total (hc : 1/2 ≤ c) (hb : 9/10 ≤ burden x i j)
    (hx : ∀ k ∈ S, x k ∈ interval) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    total c S x ≤ -1 := by
  have ha : j ∈ S.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  have h := bad_insert hc hb (S:=(S.erase i).erase j)
    (fun k hk => hx k (mem_of_mem_erase (mem_of_mem_erase hk)))
    (by rw [insert_erase ha]; exact notMem_erase _ _) (notMem_erase _ _)
  rwa [insert_erase ha,insert_erase hi] at h

end Schrijver.Circular

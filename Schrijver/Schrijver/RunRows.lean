import Schrijver.Rows

/-! # Processing labelled choices across scores with repetitions -/
noncomputable section
namespace Schrijver.Score
open Finset
open scoped Classical

/-- Evaluate all remaining labelled choices, appending the already fixed scores. -/
def pending (t q : List ℕ) (k : ℕ) : ℕ :=
  ((rows t k).map fun r => ways (r ++ q)).sum

theorem pending_perm (t : List ℕ) {q q' : List ℕ} (hp : q.Perm q') (k : ℕ) :
    pending t q k = pending t q' k := by
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun r _ => perm_ways (hp.append_left r)

theorem pending_shift (t q : List ℕ) (a k : ℕ) :
    (((rows t k).map (a :: ·)).map fun r => ways (r ++ q)).sum =
      pending t (a::q) k := by
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  exact perm_ways List.perm_middle.symm

theorem pending_step (t q : List ℕ) (a k : ℕ) :
    pending (a::t) q k =
      (if k = 0 then 0 else pending t (a::q) (k-1)) +
      (if a = 0 then 0 else pending t ((a-1)::q) k) := by
  rw [pending,rows,List.map_append,List.sum_append]
  by_cases hk : k = 0 <;> by_cases ha : a = 0 <;>
    simp only [hk,ha,if_false,if_true,List.map_nil,List.sum_nil,pending_shift]

theorem pascal_sum (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (n+2), (n+1).choose i * f i) =
      (∑ i ∈ range (n+1), n.choose i * f (i+1)) +
        ∑ i ∈ range (n+1), n.choose i * f i := by
  rw [sum_range_succ' _ (n+1)]
  simp only [Nat.choose_succ_succ,Nat.choose_zero_right,one_mul,add_mul,sum_add_distrib]
  have ht := sum_range_succ' (fun i => n.choose i * f i) (n+1)
  rw [sum_range_succ _ (n+1),Nat.choose_eq_zero_of_lt (by omega : n < n+1),
    zero_mul,add_zero,Nat.choose_zero_right,one_mul] at ht
  rw [add_assoc,← ht]

end Schrijver.Score

import Schrijver.RunRows

/-! # A binomial recurrence for any run of equal scores -/
noncomputable section
namespace Schrijver.Score
open Finset
open scoped Classical

def assign (a c i : ℕ) (q : List ℕ) : List ℕ :=
  List.replicate i a ++ (List.replicate (c-i) (a-1) ++ q)

def piece (a c : ℕ) (t q : List ℕ) (k i : ℕ) : ℕ :=
  if i ≤ k ∧ (a ≠ 0 ∨ i = c) then pending t (assign a c i q) (k-i) else 0

theorem win_piece (a c : ℕ) (t q : List ℕ) (k i : ℕ) :
    piece a (c+1) t q k (i+1) =
      if k = 0 then 0 else piece a c t (a::q) (k-1) i := by
  cases k with
  | zero => simp [piece]
  | succ k =>
    simp only [piece,Nat.succ_le_succ_iff,Nat.succ.injEq,Nat.succ_ne_zero,if_false,
      Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
    split
    · apply pending_perm
      unfold assign
      rw [Nat.succ_sub_succ_eq_sub,List.replicate_succ,List.cons_append,
        ← List.append_assoc,← List.append_assoc]
      exact List.perm_middle.symm
    · rfl

theorem lose_piece (a c : ℕ) (t q : List ℕ) (k i : ℕ) (hi : i ≤ c) :
    piece a (c+1) t q k i =
      if a = 0 then 0 else piece a c t ((a-1)::q) k i := by
  by_cases ha : a = 0
  · simp [piece,ha,show i ≠ c+1 by omega]
  · simp [piece,ha,assign,show c+1-i = c-i+1 by omega,
      List.replicate_succ' (n:=c-i) (a:=a-1)]

theorem grouped_step (a c : ℕ) (t q : List ℕ) (k : ℕ) :
    pending (List.replicate c a ++ t) q k =
      ∑ i ∈ range (c+1), c.choose i * piece a c t q k i := by
  induction c generalizing q k with
  | zero => simp [piece,assign]
  | succ c ih =>
    rw [List.replicate_succ,List.cons_append,pending_step,ih,ih,pascal_sum]
    congr 1
    · by_cases hk : k = 0 <;> simp [win_piece,hk]
    · rw [sum_congr rfl (show ∀ i ∈ range (c+1), c.choose i * piece a (c+1) t q k i =
          c.choose i * (if a = 0 then 0 else piece a c t ((a-1)::q) k i) from
            fun i hi => by rw [lose_piece _ _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))])]
      by_cases ha : a = 0 <;> simp [ha]

end Schrijver.Score

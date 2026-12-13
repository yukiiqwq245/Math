import Schrijver.ScoreList

/-! # A finite recurrence on score lists

The two branches record whether the first vertex won or lost against
the current opponent. Every choice contributes with multiplicity.
-/
namespace Schrijver.Score

def rows : List ℕ → ℕ → List (List ℕ)
  | [], k => if k = 0 then [[]] else []
  | a :: l, k =>
    (if k = 0 then [] else (rows l (k - 1)).map (a :: ·)) ++
    (if a = 0 then [] else (rows l k).map ((a - 1) :: ·))

noncomputable section
open Finset
open scoped Classical

def weighted (F : List ℕ → ℕ) {n : ℕ} (s : Fin n → ℕ) (k : ℕ) :=
  ∑ b : Fin n → Bool, if wins b = k ∧ allowed s b then F (List.ofFn (lower s b)) else 0

theorem split_weight (F : List ℕ → ℕ) {n : ℕ} (s : Fin n → ℕ) (a k : ℕ) :
    weighted F (prepend a s) k =
    (if k = 0 then 0 else weighted (fun t => F (a::t)) s (k-1)) +
    (if a = 0 then 0 else weighted (fun t => F ((a-1)::t)) s k) := by
  unfold weighted
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ b : Fin n → Bool, if wins (prepend true b) = k ∧ allowed (prepend a s) (prepend true b)
            then F (List.ofFn (lower (prepend a s) (prepend true b))) else 0) +
         (∑ b : Fin n → Bool, if wins (prepend false b) = k ∧ allowed (prepend a s) (prepend false b)
            then F (List.ofFn (lower (prepend a s) (prepend false b))) else 0) = _
  congr 1
  · cases k with
    | zero => simp [wins_prepend]
    | succ t => simp [wins_prepend,allowed_prepend,lower_prepend,dropBit,Nat.add_comm 1]
  · cases a with
    | zero => simp [allowed_prepend,dropBit]
    | succ a => simp [wins_prepend,allowed_prepend,lower_prepend,dropBit]

theorem weighted_sum (l : List ℕ) (k : ℕ) (F : List ℕ → ℕ) :
    weighted F l.get k = ((rows l k).map F).sum := by
  induction l generalizing k F with
  | nil =>
    have hw (b : Fin 0 → Bool) : wins b = 0 := by simp [wins,mark]
    have ha (b : Fin 0 → Bool) : allowed ([] : List ℕ).get b := fun i => Fin.elim0 i
    cases k <;> simp [weighted, hw, ha, rows]
  | cons a l ih =>
    have he : (a :: l).get = prepend a l.get := by
      funext i
      cases i using Fin.cases <;> simp
    rw [he,split_weight,ih,ih,rows,List.map_append,List.sum_append]
    simp only [apply_ite (List.map F),apply_ite List.sum,List.map_nil,List.sum_nil,
      List.map_map,Function.comp_def]

theorem ways_step (k : ℕ) (l : List ℕ) :
    ways (k::l) = ((rows l k).map ways).sum := by
  rw [← weighted_sum,ways]
  have ht : count (k :: l).get = count (front k l.get) := by
    apply count_congr (finSuccEquiv l.length)
    intro i
    cases i using Fin.cases <;> simp [front]
  rw [ht, recurrence, weighted]
  simp only [ofFn_count]
  congr 1
  ext b
  simp

end
end Schrijver.Score

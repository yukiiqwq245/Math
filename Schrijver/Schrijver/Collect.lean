import Schrijver.ScoreIndex

/-! # Checking all contributions with binomial multiplicity -/
noncomputable section
namespace Schrijver.Score
open Finset
open scoped Classical

def binSum (n : ℕ) (f : ℕ → Option ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | i+1 =>
    match binSum n f i, f i with
    | some a, some b => some (a + n.choose i * b)
    | _, _ => none

theorem binSum_ok (n : ℕ) {f : ℕ → Option ℕ} {g : ℕ → ℕ}
    (h : ∀ i u, f i = some u → g i = u) (m v : ℕ)
    (hv : binSum n f m = some v) :
    (∑ i ∈ range m, n.choose i * g i) = v := by
  induction m generalizing v with
  | zero => simpa [binSum] using hv
  | succ m ih =>
    rw [binSum] at hv
    split at hv
    next a b ha hb =>
      rw [sum_range_succ,ih _ ha,h _ _ hb,Option.some.inj hv]
    next => contradiction

def span : Runs → ℕ
  | [] => 0
  | (_,c)::t => c + span t

theorem span_eq (t : Runs) : (expand t).length = span t := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    cases p
    simp [expand,span,ih]

theorem pending_over (t q : List ℕ) (k : ℕ) (hk : t.length < k) : pending t q k = 0 := by
  induction t generalizing q k with
  | nil => simp [pending,rows,show k ≠ 0 by simpa using (Nat.ne_of_gt hk)]
  | cons a t ih =>
    rw [List.length_cons] at hk
    rw [pending_step,ih _ _ (by omega),ih _ _ (by omega)]
    simp

def collect (x : Index) : Runs → List ℕ → ℕ → Option ℕ
  | [], q, k => if k = 0 then lookup x q else some 0
  | (a,c)::t, q, k =>
    if c + span t < k then some 0 else
      binSum c (fun i =>
        if i ≤ k ∧ (a ≠ 0 ∨ i = c) then collect x t (assign a c i q) (k-i)
        else some 0) (c+1)

theorem collect_ok {x : Index} (hx : Correct x) (t : Runs) (q : List ℕ) (k v : ℕ)
    (hv : collect x t q k = some v) : pending (expand t) q k = v := by
  induction t generalizing q k v with
  | nil =>
    rw [collect] at hv
    split at hv
    next hk => simpa [pending,expand,rows,hk] using lookup_ok hx _ _ hv
    next hk => simp [pending,expand,rows,hk,← Option.some.inj hv]
  | cons p t ih =>
    obtain ⟨a,c⟩ := p
    rw [collect] at hv
    split at hv
    next hk =>
      exact (pending_over _ _ _ (by rwa [span_eq,span])).trans (Option.some.inj hv)
    next =>
      rw [expand,grouped_step]
      refine binSum_ok c ?_ _ _ hv
      intro i u h
      unfold piece
      split at h
      next hh => rw [if_pos hh]; exact ih _ _ _ h
      next hh => rw [if_neg hh]; exact Option.some.inj h

end Schrijver.Score

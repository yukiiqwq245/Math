import Schrijver.GroupedRows

/-! # A search index with exact equality checks at its leaves -/
noncomputable section
namespace Schrijver.Score
open Finset
open scoped Classical

abbrev Runs := List (ℕ × ℕ)

def expand : Runs → List ℕ
  | [] => []
  | (a,c)::t => List.replicate c a ++ expand t

/-- A binary search index. The split keys need not be trusted. -/
inductive Index where
  | base
  | row (k : ℕ) (t : Runs) (v : ℕ)
  | fork (cut : ℕ) (left right : Index)

def Correct : Index → Prop
  | .base => True
  | .row k t v => ways (k::expand t) = v
  | .fork _ l r => Correct l ∧ Correct r

def findValue (key : ℕ) (q : List ℕ) : Index → Option ℕ
  | .base => if q == [] then some 1 else none
  | .row k t v => if q == (k::expand t).reverse then some v else none
  | .fork c l r => if key < c then findValue key q l else findValue key q r

theorem find_ok (key : ℕ) (q : List ℕ) (v : ℕ) {x : Index} (hx : Correct x)
    (hv : findValue key q x = some v) : ways q = v := by
  induction x with
  | base =>
    rw [findValue] at hv
    split at hv
    next e => rw [eq_of_beq e]; exact ways_empty.trans (Option.some.inj hv)
    next => contradiction
  | row k t b =>
    rw [findValue] at hv
    split at hv
    next he =>
      rw [eq_of_beq he,perm_ways (List.reverse_perm _)]
      exact Eq.trans hx (Option.some.inj hv)
    next => contradiction
  | fork c l r ihl ihr =>
    rw [Correct] at hx
    rw [findValue] at hv
    split at hv
    · exact ihl hx.1 hv
    · exact ihr hx.2 hv

def keyOf : List ℕ → ℕ
  | [] => 0
  | a::t => 32^a + keyOf t

def lookup (x : Index) (q : List ℕ) : Option ℕ :=
  if q.any (fun a => decide (q.length ≤ a)) then some 0
  else findValue (keyOf q) q x

theorem lookup_ok {x : Index} (hx : Correct x) (q : List ℕ) (v : ℕ)
    (hv : lookup x q = some v) : ways q = v := by
  unfold lookup at hv
  split at hv
  next he =>
    obtain ⟨a,ha,h⟩ := List.any_eq_true.mp he
    exact (ways_bad ha (of_decide_eq_true h)).trans (Option.some.inj hv)
  next => exact find_ok _ _ _ hx hv

end Schrijver.Score

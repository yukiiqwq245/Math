import Schrijver.Collect

/-! # Certifying a tournament count with grouped rows -/
noncomputable section
namespace Schrijver.Score
open Finset
open scoped Classical

def inspect (x : Index) : Index → Bool
  | .base => true
  | .row k t v => collect x t [] k == some v
  | .fork _ l r => inspect x l && inspect x r

theorem certify {x y : Index} (hx : Correct x) (h : inspect x y = true) : Correct y := by
  induction y with
  | base => trivial
  | row k t v =>
    have hv : collect x t [] k = some v := eq_of_beq h
    have hh := collect_ok hx _ _ _ _ hv
    rw [Correct,ways_step]
    simpa [pending] using hh
  | fork c l r ihl ihr =>
    rw [inspect,Bool.and_eq_true] at h
    exact And.intro (ihl h.1) (ihr h.2)

theorem combine {l r : Index} (c : ℕ) (hl : Correct l) (hr : Correct r) :
    Correct (.fork c l r) := And.intro hl hr

theorem base_ok : Correct .base := True.intro

theorem read_regular {x : Index} (hx : Correct x) (k v : ℕ)
    (hv : findValue 0 (List.replicate (k+k+1) k) x = some v) :
    tournament (k+k+1) = v :=
  (regular_ways k).symm.trans (find_ok _ _ _ hx hv)

end Schrijver.Score

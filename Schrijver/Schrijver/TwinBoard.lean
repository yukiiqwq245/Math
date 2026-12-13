import Schrijver.TwoSided

/-! # A set of independent vertices with a common set of twin neighbours -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}

/-- Independent vertices with a common neighbourhood consisting of twins. -/
structure Board (G : SimpleGraph V) (B W : Finset V) : Prop where
  sep : Disjoint B W
  row : ∀ i ∈ W, nbr G i = B
  same : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Twins G i j

theorem Board.neighbour (h : Board G B W) (hi : i ∈ W) (j : V) :
    G.Adj i j ↔ j ∈ B := by rw [← mem_nbr,h.row i hi]

theorem Board.independent (h : Board G B W) (hi : i ∈ W) (hj : j ∈ W) :
    ¬ G.Adj i j := fun he => disjoint_left.mp h.sep ((h.neighbour hi _).mp he) hj

theorem Board.twins (h : Board G B W) (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v) :
    Twins G u v :=
  ⟨hne,fun j _ => (h.neighbour hu j).trans (h.neighbour hv j).symm⟩

theorem Board.stay (h : Board G B W) (hu : u ∈ W) (hv : v ∈ W)
    (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) : Twins (cutPair G u v) x y := by
  have ho (z) (hz : z ∈ B) : others u v z :=
    ⟨fun e => disjoint_left.mp h.sep hz (e.symm ▸ hu),
      fun e => disjoint_left.mp h.sep hz (e.symm ▸ hv)⟩
  refine ⟨hne,fun i hi => ?_⟩
  simp only [cut_adj,ho _ hx,ho _ hy,(h.same x hx y hy hne).same i hi]

def balancedRows (W : Finset V) (t : V → ℕ) :=
  ∀ i ∈ W, ∀ j ∈ W, t i ≤ t j + 1

def slide (u v : V) (r : V → ℕ) (i : V) :=
  if i = u then r i - 1 else if i = v then r i + 1 else r i

omit [Fintype V] in
theorem slide_left (r : V → ℕ) (u v : V) : slide u v r u = r u - 1 := if_pos rfl

omit [Fintype V] in
theorem slide_right (r : V → ℕ) (hne : u ≠ v) : slide u v r v = r v + 1 :=
  by simp [slide,hne.symm]

omit [Fintype V] in
theorem slide_other (r : V → ℕ) (hi : others u v i) : slide u v r i = r i := by
  simp [slide,hi.1,hi.2]

omit [Fintype V] in
theorem sum_two (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v) (r : V → ℕ) :
    (∑ i ∈ W, r i) = r u + r v + ∑ i ∈ W \ {u,v}, r i := by
  have hs : {u,v} ⊆ W := insert_subset hu (singleton_subset_iff.mpr hv)
  rw [← sum_sdiff hs,sum_insert (by simpa using hne),sum_singleton,add_comm]

omit [Fintype V] in
theorem away_pair (hi : i ∈ W \ {u,v}) : i ∈ W ∧ others u v i := by
  simpa [others] using hi

end Schrijver.Transfer

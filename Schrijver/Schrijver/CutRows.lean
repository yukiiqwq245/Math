import Schrijver.PairGraph

/-! # Rebuilding orientations after removing two vertices -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}

/-- The extra slot has to be used exactly once if the twins are adjacent. -/
def Link (G : SimpleGraph V) (u v : V) (P : Duo V) :=
  G.Adj u v → (u ∈ P.1 ↔ u ∉ P.2)

def debt (S : Finset V) (P : Duo V) (i : V) : ℕ :=
  (if i ∈ S \ P.1 then 1 else 0) + (if i ∈ S \ P.2 then 1 else 0)

def fillAt (S : Finset V) (u v : V) (P : Duo V) (i : V) : Finset V :=
  (if i ∈ S \ P.1 then {u} else ∅) ∪
  (if i ∈ S \ P.2 then {v} else ∅)

def rebuild (G : SimpleGraph V) (u v : V) (P : Duo V) (Y : Row V) : Row V :=
  fun i => if i = u then P.1.image (Equiv.swap u v) else if i = v then P.2
    else Y i ∪ fillAt (nbr G v) u v P i

def completes (G : SimpleGraph V) (u v : V) (r : V → ℕ) (P : Duo V) :=
  (directed (cutPair G u v)).filter (fun Y =>
    Link G u v P ∧ ∀ i, others u v i → (Y i).card + debt (nbr G v) P i = r i)

def weight (G : SimpleGraph V) (u v : V) (r : V → ℕ) (P : Duo V) : ℝ :=
  (completes G u v r P).card

@[simp] theorem mem_completes : Y ∈ completes G u v r P ↔
    Directs (cutPair G u v) Y ∧ Link G u v P ∧
    ∀ i, others u v i → (Y i).card + debt (nbr G v) P i = r i :=
  by simp [completes]

theorem left_row (G : SimpleGraph V) (u v : V) (P : Duo V) (Y : Row V) :
    rebuild G u v P Y u = P.1.image (Equiv.swap u v) := if_pos rfl

theorem right_row (hne : u ≠ v) (G : SimpleGraph V) (P : Duo V) (Y : Row V) :
    rebuild G u v P Y v = P.2 := by simp [rebuild,hne.symm]

theorem other_row (hi : others u v i) (G : SimpleGraph V) (P : Duo V) (Y : Row V) :
    rebuild G u v P Y i = Y i ∪ fillAt (nbr G v) u v P i := by
  simp [rebuild,hi.1,hi.2]

omit [Fintype V] in
theorem fill_rule {S : Finset V} : j ∈ fillAt S u v P i ↔
    (j = u ∧ i ∈ S \ P.1) ∨ (j = v ∧ i ∈ S \ P.2) := by
  unfold fillAt
  split <;> split <;> simp_all

theorem from_others (hi : others u v i) :
    j ∈ rebuild G u v P Y i ↔
      j ∈ Y i ∨ (j = u ∧ i ∈ nbr G v \ P.1) ∨ (j = v ∧ i ∈ nbr G v \ P.2) := by
  rw [other_row hi,mem_union,fill_rule]

theorem rebuild_card (h : Twins G u v) (hy : Directs (cutPair G u v) Y)
    (hi : others u v i) (P : Duo V) :
    (rebuild G u v P Y i).card = (Y i).card + debt (nbr G v) P i := by
  have hd : Disjoint (Y i) (fillAt (nbr G v) u v P i) := by
    apply disjoint_left.mpr
    intro j hj hz
    obtain ⟨h1,h2⟩ := (hy.adj hj).2.2
    rw [fill_rule] at hz
    exact hz.elim (fun a => h1 a.1) (fun a => h2 a.1)
  rw [other_row hi,card_union_of_disjoint hd]
  congr 1
  unfold fillAt debt
  split <;> split <;> simp [h.ne]

end Schrijver.Transfer

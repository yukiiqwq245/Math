import Schrijver.ActiveToggle
import Schrijver.RowRatio

/-! # Recording two rows at twin vertices -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}

def scored (G : SimpleGraph V) (r : V → ℕ) :=
  (directed G).filter (fun X => ∀ i, (X i).card = r i)

def count (G : SimpleGraph V) (r : V → ℕ) : ℝ := (scored G r).card

@[simp] theorem mem_scored :
    X ∈ scored G r ↔ Directs G X ∧ ∀ i, (X i).card = r i := by simp [scored]

theorem count_nn (G : SimpleGraph V) (r : V → ℕ) : 0 ≤ count G r :=
  Nat.cast_nonneg _

def project (G : SimpleGraph V) (X : Row V) : Row V := fun i => X i ∩ nbr G i

@[simp] theorem mem_project : j ∈ project G X i ↔ j ∈ X i ∧ G.Adj i j := by
  simp [project]

theorem project_dir (hl : H ≤ G) (hx : Directs G X) : Directs H (project H X) := by
  constructor
  · intro i j
    rw [mem_project,mem_project]
    constructor
    · intro h
      exact ((hx.cover _ _).mp (hl h)).imp (fun e => ⟨e,h⟩) (fun e => ⟨e,h.symm⟩)
    · exact fun h => h.elim And.right (fun h => h.2.symm)
  · intro i j ha hb
    exact hx.disjoint _ _ (mem_project.mp ha).1 (mem_project.mp hb).1

def others (u v i : V) := i ≠ u ∧ i ≠ v

def cutPair (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ others u v i ∧ others u v j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [Fintype V] in
@[simp] theorem cut_adj :
    (cutPair G u v).Adj i j ↔ G.Adj i j ∧ others u v i ∧ others u v j := Iff.rfl

omit [Fintype V] in
theorem cut_le (G : SimpleGraph V) (u v : V) : cutPair G u v ≤ G :=
  fun _ _ h => h.1

structure Twins (G : SimpleGraph V) (u v : V) : Prop where
  ne : u ≠ v
  same : ∀ i, others u v i → (G.Adj u i ↔ G.Adj v i)

def record (u v : V) (X : Row V) : Duo V := ((X u).image (Equiv.swap u v),X v)

omit [Fintype V] in
theorem image_swap {A : Finset V} :
    i ∈ A.image (Equiv.swap u v) ↔ Equiv.swap u v i ∈ A := by
  rw [mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩; rwa [Equiv.swap_apply_self]
  · exact fun h => ⟨_,h,Equiv.swap_apply_self _ _ _⟩

omit [Fintype V] in
theorem Twins.switch (h : Twins G u v) (i : V) :
    G.Adj u (Equiv.swap u v i) ↔ G.Adj v i := by
  by_cases hi : i = u
  · subst i
    rw [Equiv.swap_apply_left]
    exact SimpleGraph.adj_comm G _ _
  by_cases hi' : i = v
  · subst i; simp
  rw [Equiv.swap_apply_of_ne_of_ne hi hi',h.same i ⟨hi,hi'⟩]

theorem Twins.record_mem (h : Twins G u v) (hx : Directs G X) (hu : (X u).card = a)
    (hv : (X v).card = b) : record u v X ∈ family (nbr G v) a b := by
  rw [mem_family,record]
  refine ⟨⟨?_,(card_image_of_injective _ (Equiv.swap u v).injective).trans hu⟩,hx.sub _,hv⟩
  exact fun i hi => mem_nbr.mpr ((h.switch _).mp (hx.adj (image_swap.mp hi)))

end Schrijver.Transfer

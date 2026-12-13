import Schrijver.CoreEdges
import Schrijver.Separation

/-! # Completing the missing edges inside the common row -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}

theorem edgeless (V : Type) [Fintype V] : epsilon (⊥ : SimpleGraph V) = 1 := by
  have he : ∀ i, nbr (⊥ : SimpleGraph V) i = ∅ := by intro i; ext; simp
  let hs : EO (⊥ : SimpleGraph V) := by
    refine ⟨fun _ => ∅,⟨?_,?_⟩,?_⟩
    · simp
    · simp
    · simp [Balanced,deg,he]
  rw [epsilon_card,Fintype.card_eq_one_iff]
  refine ⟨hs,fun Y => ?_⟩
  apply Subtype.ext
  funext i
  have h := Y.property.1.sub i
  rw [he] at h
  exact subset_empty.mp h

theorem complete_count (U : Finset V) :
    epsilon (completeOn U) = tournament U.card := by
  have h : ClosedPart (completeOn U) (fun i => i ∈ U) := fun _ _ e _ => e.2.1
  have h1 : part (completeOn U) (fun i => i ∈ U) = ⊤ := by
    ext i j
    change (completeOn U).Adj i.val j.val ↔ _
    rw [complete_adj,SimpleGraph.top_adj]
    simp only [i.property,j.property,true_and,ne_eq,Subtype.val_inj]
  have h2 : part (completeOn U) (fun i => i ∉ U) = ⊥ := by
    ext i j
    change (completeOn U).Adj i.val j.val ↔ _
    simp [i.property]
  rw [h.epsilon_split,h1,h2,edgeless,mul_one,complete_eq]
  rw [Fintype.card_subtype]
  simp

def fuse (X Y : Row V) : Row V := fun i => X i ∪ Y i

omit [Fintype V] in
theorem fuse_dir (hb : Disjoint B W) (hx : Directs (core B W) X) (hy : Directs (completeOn W) Y) :
    Directs (completeOn (B ∪ W)) (fuse X Y) := by
  constructor
  · intro i j
    rw [complete_split,hx.cover,hy.cover,fuse,fuse,mem_union,mem_union]
    tauto
  intro i j hi hj
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact hx.disjoint _ _ hi hj
  · exact no_cross hb (hx.adj hi) (hy.adj hj).symm
  · exact no_cross hb (hx.adj hj) (hy.adj hi).symm
  · exact hy.disjoint _ _ hi hj

omit [Fintype V] in
theorem fuse_count (hb : Disjoint B W) (hx : Directs (core B W) X)
    (hy : Directs (completeOn W) Y) (i : V) :
    (fuse X Y i).card = (X i).card + (Y i).card :=
  card_union_of_disjoint (disjoint_left.mpr fun _ h h' => no_cross hb (hx.adj h) (hy.adj h'))

theorem fuse_left (hb : Disjoint B W) (hx : Directs (core B W) X)
    (hy : Directs (completeOn W) Y) :
    project (core B W) (fuse X Y) = X := by
  ext i j
  rw [mem_project,fuse,mem_union]
  exact ⟨fun h => h.1.resolve_right (fun h' => no_cross hb h.2 (hy.adj h')),
    fun h => ⟨Or.inl h,hx.adj h⟩⟩

theorem fuse_right (hb : Disjoint B W) (hx : Directs (core B W) X)
    (hy : Directs (completeOn W) Y) :
    project (completeOn W) (fuse X Y) = Y := by
  ext i j
  rw [mem_project,fuse,mem_union]
  exact ⟨fun h => h.1.resolve_left (fun h' => no_cross hb (hx.adj h') h.2),
    fun h => ⟨Or.inr h,hy.adj h⟩⟩

end Schrijver.Transfer

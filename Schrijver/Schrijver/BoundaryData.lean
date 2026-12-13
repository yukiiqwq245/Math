import Schrijver.CoreProjection

/-! # Which directions determine the remaining row sizes -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Transfer Scalar

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
  {i j u v : V} {X Y Z D : Row V} {d m c : ℕ}


def boundary (G : SimpleGraph V) (S B W : Finset V) (X : Row V) :=
  (trim (S \ (B ∪ W)) X,project (inducedOn G W) X)

def slice (G : SimpleGraph V) (S B W : Finset V) (p : Row V × Row V) :=
  (states G S).filter fun X => boundary G S B W X = p

variable {p : Row V × Row V}

@[simp] theorem mem_slice : X ∈ slice G S B W p ↔
    State G S X ∧ boundary G S B W X = p := by simp [slice]

theorem fixed_outer (hx : X ∈ slice G S B W p) (hz : Z ∈ slice G S B W p)
    (hi : i ∉ B ∪ W) : X i = Z i := by
  obtain ⟨hx,h1⟩ := mem_slice.mp hx
  obtain ⟨hz,h2⟩ := mem_slice.mp hz
  by_cases hs : i ∈ S
  · have hh := congrFun (congrArg Prod.fst (h1.trans h2.symm)) i
    have ht : i ∈ S \ (B ∪ W) := mem_sdiff.mpr ⟨hs,hi⟩
    simpa only [boundary,trim_on ht] using hh
  rw [hx.off _ hs,hz.off _ hs]

theorem fixed_inner (hx : X ∈ slice G S B W p) (hz : Z ∈ slice G S B W p)
    (hi : i ∈ W) (hj : j ∈ W) (e : G.Adj i j) : j ∈ X i ↔ j ∈ Z i := by
  have hh := congrFun (congrArg Prod.snd
    ((mem_slice.mp hx).2.trans (mem_slice.mp hz).2.symm)) i
  change project (inducedOn G W) X i = project (inducedOn G W) Z i at hh
  have h1 := congrArg (fun A => j ∈ A) hh
  simpa [hi,hj,e] using Iff.of_eq h1

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem boundary_valid (hx : X ∈ states G S) :
    boundary G S B W X ∈ states G (S \ (B ∪ W)) ×ˢ directed (inducedOn G W) := by
  have hs := mem_states.mp hx
  refine mem_product.mpr ⟨mem_states.mpr (hs.restrict sdiff_subset),mem_directed.mpr ?_⟩
  apply Transfer.of_flip (fun _ _ ha => (mem_project.mp ha).2)
  intro i j e
  rw [mem_project,mem_project,and_iff_left e,and_iff_left e.symm]
  exact hs.flip _ _ (mem_near.mpr ⟨h.row_sub e.1,h.row_sub e.2.1,e.2.2⟩)

theorem fixed_spare (he : EvenDegrees G) (hx : X ∈ slice G S B W p)
    (hz : Z ∈ slice G S B W p) (hi : i ∈ W) : X i \ B = Z i \ B := by
  ext j
  rw [mem_sdiff,mem_sdiff]
  by_cases hj : j ∈ B
  · simp [hj]
  have h1 := (mem_slice.mp hx).1
  have h2 := (mem_slice.mp hz).1
  by_cases e : G.Adj i j
  · by_cases hw : j ∈ W
    · rw [fixed_inner hx hz hi hw e]
    have hn : j ∈ near G S i := adj_near (h.capacities he hi).1 e
    rw [h1.flip _ _ hn,h2.flip _ _ hn,
      fixed_outer hx hz (show j ∉ B ∪ W by simp [hj,hw])]
  have h3 : j ∉ X i := fun u => e (mem_nbr.mp (h1.sub _ u))
  have h4 : j ∉ Z i := fun u => e (mem_nbr.mp (h2.sub _ u))
  simp [h3,h4]

end TwinSet

end Schrijver.Loop

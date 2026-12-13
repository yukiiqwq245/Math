import Schrijver.LoopMean

/-! # The averaged cost for every starting pairing of a dense block -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
  {X Y : Row V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
  {m : Sys V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}

theorem outer_groups (h : TwinSet G S B W d) :
    (Subdivision.boundary G (B ∪ W)).image Prod.snd = exterior G B W := by
  ext i
  constructor
  · intro hi
    obtain ⟨⟨j,i⟩,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨he,_,hn⟩ := boundary_mem.mp hj
    exact mem_biUnion.mpr ⟨j,BlockEnd.meets h hj,mem_sdiff.mpr ⟨mem_nbr.mpr he,hn⟩⟩
  · intro hi
    obtain ⟨j,hj,hh⟩ := mem_biUnion.mp hi
    obtain ⟨he,hn⟩ := mem_sdiff.mp hh
    exact mem_image.mpr ⟨(j,i),boundary_mem.mpr
      ⟨mem_nbr.mp he,mem_union_right _ hj,hn⟩,rfl⟩

theorem block_average (h : DenseBlock G S B W d) (he : EvenDegrees G) (hc : G.Preconnected)
    (hz : cutSize G B W ≠ 0) (hp : Pairs (Subdivision.boundary G (B ∪ W)) p) :
    ∑ σ ∈ shuffles (Subdivision.boundary G (B ∪ W)), localMass G B W (transport p σ) ≤
      ((shuffles (Subdivision.boundary G (B ∪ W))).card:ℝ) *
      exp (fullValue G (B ∪ W) + penalty G B W d) := by
  refine Exterior.Block.mean h he hc hz (fun _ hs => transport_pairs hp hs) ?_
  rw [Exterior.multiplicity,← outer_groups h.toTwinSet]
  exact loop_sum hp

end Schrijver.Cutset

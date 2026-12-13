import Schrijver.LocalCost
import Schrijver.MeanCost

/-! # Averaging over completions of a given boundary -/
noncomputable section
namespace Schrijver.Exterior
open Real Finset Scalar Loop Network Subdivision Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {i j v : V} {d l z E : ℕ} {J R : Finset (V × V)}
  {p : V × V → V × V}

theorem Block.mean {A : Type} {s : Finset A} {p : A → V × V → V × V}
    (h : DenseBlock G S B W d) (he : EvenDegrees G) (hc : G.Preconnected)
    (hz : cutSize G B W ≠ 0)
    (hp : ∀ i ∈ s, Pairs (Subdivision.boundary G (B ∪ W)) (p i))
    (hm : ∑ i ∈ s, (loopCount G B W (p i):ℝ) ≤ s.card*(extraLoops (multiplicity G B W):ℝ)) :
    ∑ i ∈ s, localMass G B W (p i) ≤
      (s.card:ℝ)*exp (fullValue G (B ∪ W) + penalty G B W d) := by
  refine mean_cap (Block.params h he hc hz) ?_ (fun _ _ => Block.loops_le h _) hm
  intro i hi
  exact (Real.log_le_iff_le_exp
    (BlockEnd.completed_pos h.toTwinSet (hp i hi) he)).mp
      (Block.local_upper h he (hp i hi))

end Schrijver.Exterior

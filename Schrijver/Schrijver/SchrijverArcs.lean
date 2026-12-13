import Schrijver.OrderedPairs
import Schrijver.ConjectureB

/-! # The sharp theorem in the ordered-pair representation -/
noncomputable section
namespace Schrijver
open Real Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- An independent formulation that counts finite arc sets with identical in- and outdegrees. -/
theorem schrijver_arcs [DecidableRel G.Adj] (he : ∀ i, Even (G.degree i)) :
    (arcCount G:ℝ) ≤
      ∏ i, (arcCount (⊤ : SimpleGraph (Fin (G.degree i + 1))):ℝ)^(((G.degree i:ℝ)+1)⁻¹) ∧
    ((arcCount G:ℝ) =
      ∏ i, (arcCount (⊤ : SimpleGraph (Fin (G.degree i + 1))):ℝ)^(((G.degree i:ℝ)+1)⁻¹) ↔
      ∀ i j, G.Reachable i j → i ≠ j → G.Adj i j) := by
  simp only [arcCount_eq]
  exact schrijver he

end Schrijver

import Schrijver.TotalOutside

/-! # Schrijver's Conjecture B and the equality case -/
noncomputable section
namespace Schrijver
open Real Finset
open scoped Classical

open Loop Circular
variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- The strict inequality at the final residual degree sequences. -/
theorem strict_narrow (he : EvenDegrees G) (hn : NarrowCase G d) :
    (epsilon G : ℝ) < target G :=
  strict_of_outer he hn (fun o => total_outside G univ (rare G d) o d)

/-- The sharp bound including equality, for arbitrary finite simple graphs of even degrees. -/
theorem sharp_all (he : EvenDegrees G) : Sharp G :=
  only_narrow (fun _ _ _ _ _ hv hn => strict_narrow hv hn) he

/-- Schrijver's Conjecture B, in the form defined in the model. -/
theorem conjectureB : ConjectureB :=
  fun _ _ _ he => (sharp_all he).1

/-- The equality condition includes isolated vertices and the empty graph. -/
theorem equality_all (he : EvenDegrees G) :
    (epsilon G : ℝ) = target G ↔ ∀ i j, G.Reachable i j → i ≠ j → G.Adj i j :=
  (sharp_all he).2

/-- The product inequality and the equality classification with mathlib's graph degree. -/
theorem schrijver [DecidableRel G.Adj] (he : ∀ i, Even (G.degree i)) :
    (epsilon G:ℝ) ≤ ∏ i, (epsilon (K (G.degree i + 1)):ℝ)^(((G.degree i:ℝ)+1)⁻¹) ∧
    ((epsilon G:ℝ) = ∏ i, (epsilon (K (G.degree i + 1)):ℝ)^(((G.degree i:ℝ)+1)⁻¹) ↔
      ∀ i j, G.Reachable i j → i ≠ j → G.Adj i j) := by
  have h := sharp_all (G:=G) (fun i => by rw [deg_eq_degree]; exact he i)
  have h1 : target G =
      ∏ i, (epsilon (K (G.degree i + 1)):ℝ)^(((G.degree i:ℝ)+1)⁻¹) := by
    rw [target]
    apply prod_congr rfl
    intro i _
    rw [deg_eq_degree]
    rfl
  rw [Sharp,h1] at h
  exact h

end Schrijver

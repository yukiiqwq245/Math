import Schrijver.Twins14

/-! # Schrijver's conjecture with equality through maximum degree fourteen -/
noncomputable section
namespace Schrijver
open Real Finset
open scoped Classical

open Loop Scalar
variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem enough_upto14 {d : ℕ} (he : Even d) (hd : d ≤ 14) : Enough d := by
  by_cases hl : d ≤ 12
  · exact enough_low hl
  have h : d = 14 := by obtain ⟨k,hk⟩ := he; omega
  rw [h]
  exact enough14

theorem slack14 (he : EvenDegrees G) (hc : G.Preconnected) (hn : ¬CliqueComponents G)
    (hd : ∀ i, deg G i ≤ 14) : 0 < slack G price univ := by
  have hp : Above G price := fun i => price_above (he i) (enough_upto14 (he i) (hd i))
  apply residual_strict he hp hc hn
  intro S B d h
  obtain ⟨i,hi⟩ := h.members
  have hx := h.sixteen he hp hc
  have heq := h.toBlock.deg_eq hi
  have hu := hd i
  omega

/-- Sharp Schrijver inequality on arbitrary finite simple graphs of
maximum degree at most fourteen with all degrees even. No condition on
the order or connectedness of the graph is imposed. -/
theorem sharp_degree_fourteen (he : EvenDegrees G) (hd : ∀ i, deg G i ≤ 14) : Sharp G := by
  refine by_components (fun _ _ H => ∀ i, deg H i ≤ 14) ?_ ?_ he hd
  · intro W _ H s _ h hu i
    rw [h.deg_part]
    exact hu _
  · intro W _ H hc hh hu
    by_cases hn : CliqueComponents H
    · exact sharp_of_cliques hh hn
    exact sharp_of_strict hh hn (slack14 hh hc hn hu)

theorem conjectureB_degree_fourteen (he : EvenDegrees G) (hd : ∀ i, deg G i ≤ 14) :
    (epsilon G:ℝ) ≤ ∏ i, (epsilon (K (deg G i + 1)):ℝ)^(((deg G i:ℝ)+1)⁻¹) :=
  (sharp_degree_fourteen he hd).1

theorem equality_degree_fourteen (he : EvenDegrees G) (hd : ∀ i, deg G i ≤ 14) :
    (epsilon G:ℝ) = target G ↔ ∀ i j, G.Reachable i j → i ≠ j → G.Adj i j :=
  (sharp_degree_fourteen he hd).2

/-- Statement in terms of mathlib's standard graph degree. -/
theorem sharp14 [DecidableRel G.Adj] (he : ∀ i, Even (G.degree i))
    (hd : ∀ i, G.degree i ≤ 14) :
    (epsilon G:ℝ) ≤ ∏ i, (epsilon (K (G.degree i + 1)):ℝ)^(((G.degree i:ℝ)+1)⁻¹) ∧
    ((epsilon G:ℝ) = ∏ i, (epsilon (K (G.degree i + 1)):ℝ)^(((G.degree i:ℝ)+1)⁻¹) ↔
      ∀ i j, G.Reachable i j → i ≠ j → G.Adj i j) := by
  have h := sharp_degree_fourteen (G:=G) (fun i => by rw [deg_eq_degree]; exact he i)
      (fun i => by rw [deg_eq_degree]; exact hd i)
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

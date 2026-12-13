import Schrijver.Stopping
import Schrijver.Fast19

/-! # Schrijver's conjecture with equality through maximum degree eighteen -/
noncomputable section
namespace Schrijver
open Real Finset
open scoped Classical

open Loop Scalar
variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Scalar

theorem count17 : N17 = tournament (16+1) := Fast19.tournament17.symm
theorem count19 : N19 = tournament (18+1) := Fast19.tournament19.symm

theorem tab16 : listed 16 N17 := ⟨by decide,by decide,count17⟩
theorem tab18 : listed 18 N19 := ⟨by decide,by decide,count19⟩

end Scalar

theorem enough_upto18 {d : ℕ} (he : Even d) (hd : d ≤ 18) : Enough d :=
  enough18_of_table tab18 tab16 d he hd

theorem Loop.Residual.twenty {S B : Finset V} {d : ℕ} (h : Residual G price S B d)
    (he : EvenDegrees G) (hp : Above G price) (hc : G.Preconnected) : 20 ≤ d :=
  h.twenty_if he hp hc tab18 tab16

theorem sharp_degree_sixteen (he : EvenDegrees G) (hd : ∀ i, deg G i ≤ 16) : Sharp G :=
  sharp16_table tab16 he hd

/-- The sharp product bound for every finite simple graph with even degrees
at most eighteen. The order and the number of components are arbitrary. -/
theorem sharp_degree_eighteen (he : EvenDegrees G) (hd : ∀ i, deg G i ≤ 18) : Sharp G :=
  sharp18_table tab18 tab16 he hd

theorem conjectureB_degree_eighteen (he : EvenDegrees G) (hd : ∀ i, deg G i ≤ 18) :
    (epsilon G:ℝ) ≤ ∏ i, (epsilon (K (deg G i + 1)):ℝ)^(((deg G i:ℝ)+1)⁻¹) :=
  (sharp_degree_eighteen he hd).1

theorem equality_degree_eighteen (he : EvenDegrees G) (hd : ∀ i, deg G i ≤ 18) :
    (epsilon G:ℝ) = target G ↔ ∀ i j, G.Reachable i j → i ≠ j → G.Adj i j :=
  (sharp_degree_eighteen he hd).2

/-- Statement in terms of mathlib's standard graph degree. -/
theorem sharp18 [DecidableRel G.Adj] (he : ∀ i, Even (G.degree i))
    (hd : ∀ i, G.degree i ≤ 18) :
    (epsilon G:ℝ) ≤ ∏ i, (epsilon (K (G.degree i + 1)):ℝ)^(((G.degree i:ℝ)+1)⁻¹) ∧
    ((epsilon G:ℝ) = ∏ i, (epsilon (K (G.degree i + 1)):ℝ)^(((G.degree i:ℝ)+1)⁻¹) ↔
      ∀ i j, G.Reachable i j → i ≠ j → G.Adj i j) := by
  have h := sharp_degree_eighteen (G:=G) (fun i => by rw [deg_eq_degree]; exact he i)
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

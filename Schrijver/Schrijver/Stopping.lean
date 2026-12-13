import Schrijver.TwoMoves
import Schrijver.Fourteen

/-! # A cutoff criterion for bounded maximum degree -/
noncomputable section
namespace Schrijver
open Real Finset
open scoped Classical

open Loop Scalar
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}

/-- A scalar lower bound and a residual cutoff imply both assertions
for graphs with any number of vertices. -/
theorem sharp_upto (hm : ∀ d, Even d → d ≤ m → Enough d)
    (hcut : ∀ {W : Type} [Fintype W] {H : SimpleGraph W} {S B : Finset W} {d : ℕ},
      Residual H price S B d → EvenDegrees H → Above H price → H.Preconnected → m < d)
    (he : EvenDegrees G) (hd : ∀ i, deg G i ≤ m) : Sharp G := by
  refine by_components (fun _ _ H => ∀ i, deg H i ≤ m) ?_ ?_ he hd
  · intro W _ H s _ h hu i
    rw [h.deg_part]
    exact hu _
  · intro W _ H hc hh hu
    by_cases hn : CliqueComponents H
    · exact sharp_of_cliques hh hn
    have hp : Above H price := fun i => price_above (hh i) (hm _ (hh i) (hu i))
    apply sharp_of_strict hh hn
    apply residual_strict hh hp hc hn
    intro S B d h
    obtain ⟨i,hi⟩ := h.members
    have hx := hcut h hh hp hc
    have heq := h.toBlock.deg_eq hi
    have hv := hu i
    omega

theorem enough16_of_table (hx : listed 16 N17) (d : ℕ) (he : Even d) (hd : d ≤ 16) :
    Enough d := by
  by_cases hl : d ≤ 14
  · exact enough_upto14 he hl
  have h : d = 16 := by obtain ⟨k,hk⟩ := he; omega
  rw [h]
  exact (grade16 hx).1

theorem enough18_of_table (hx : listed 18 N19) (hy : listed 16 N17)
    (d : ℕ) (he : Even d) (hd : d ≤ 18) : Enough d := by
  by_cases hl : d ≤ 16
  · exact enough16_of_table hy d he hl
  have h : d = 18 := by obtain ⟨k,hk⟩ := he; omega
  rw [h]
  exact (grade18 hx hy).1

theorem sharp16_table (hx : listed 16 N17) (he : EvenDegrees G) (hd : ∀ i, deg G i ≤ 16) :
    Sharp G := by
  refine sharp_upto (enough16_of_table hx) ?_ he hd
  intro W _ H S B d h he hp hc
  exact lt_of_lt_of_le (by decide : 16 < 18) (h.eighteen_if he hp hc hx)

theorem sharp18_table (hx : listed 18 N19) (hy : listed 16 N17)
    (he : EvenDegrees G) (hd : ∀ i, deg G i ≤ 18) : Sharp G := by
  refine sharp_upto (enough18_of_table hx hy) ?_ he hd
  intro W _ H S B d h he hp hc
  exact lt_of_lt_of_le (by decide : 18 < 20) (h.twenty_if he hp hc hx hy)

end Schrijver

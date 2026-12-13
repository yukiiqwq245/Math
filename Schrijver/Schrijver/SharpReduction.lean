import Schrijver.NarrowCase

/-! # The reduction with only the five-or-more deficient vertices case -/
noncomputable section
namespace Schrijver
open Real Finset
open scoped Classical

open Loop Scalar
variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem off_narrow (he : EvenDegrees G) (hc : G.Preconnected)
    (hs : ∀ d, ¬NarrowCase G d) (hl : ∀ i, 20 ≤ deg G i → Enough (deg G i)) :
    Sharp G := by
  by_cases hn : CliqueComponents G
  · exact sharp_of_cliques he hn
  have hp : Above G price := by
    intro i
    apply price_above (he i)
    by_cases ht : 20 ≤ deg G i
    · exact hl i ht
    obtain ⟨m,hm⟩ := he i
    exact enough_upto18 (he i) (by omega)
  exact sharp_of_strict he hn (narrow_slack he hc hn hp (fun _ _ => rfl)
    (fun _ _ _ => le_rfl) hs)

theorem sharp_reduction
    (hl : ∀ d, 20 ≤ d → Even d → Enough d)
    (hn : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (d : ℕ),
      H.Preconnected → EvenDegrees H → NarrowCase H d → Sharp H)
    (he : EvenDegrees G) : Sharp G := by
  refine by_components (fun _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial) ?_ he trivial
  intro W _ H hc hh _
  by_cases h : ∃ d, NarrowCase H d
  · obtain ⟨d,hd⟩ := h
    exact hn W H d hc hh hd
  exact off_narrow hh hc (fun d hd => h ⟨d,hd⟩) (fun i hi => hl _ hi (hh i))

/-- Strict inequality on the residual family suffices for the full equality criterion. -/
theorem strict_reduction
    (hl : ∀ d, 20 ≤ d → Even d → Enough d)
    (hn : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (d : ℕ),
      H.Preconnected → EvenDegrees H → NarrowCase H d → (epsilon H : ℝ) < target H)
    (he : EvenDegrees G) : Sharp G := by
  refine sharp_reduction hl (fun W _ H d hc hh ht => ?_) he
  have hu := hn W H d hc hh ht
  exact ⟨hu.le,iff_of_false hu.ne (fun h => hu.ne (equality_of_cliques hh h))⟩

end Schrijver

import Schrijver.Descent

/-! # The all-open bound at every active set -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

theorem open_only (he : EvenDegrees G) (hp : Above G p)
    (ho : ∀ i ∈ S, size G S i < deg G i) : log (F G S) ≤ budget G p S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp [F_empty he,budget]
    obtain ⟨i,hi,hm⟩ := exists_max_image S (size G S) hs
    have hx := (open_gain he hp hi (ho i hi).ne (fun j hj => hm j (mem_near.mp hj).2.1)).1
    have ht : ∀ j ∈ S.erase i, size G (S.erase i) j < deg G j := by
      intro j hj
      refine lt_of_le_of_lt (card_le_card ?_) (ho j (mem_erase.mp hj).2)
      intro a ha
      obtain ⟨h1,h2,e⟩ := mem_near.mp ha
      exact mem_near.mpr ⟨(mem_erase.mp h1).2,(mem_erase.mp h2).2,e⟩
    have hy := ih _ (erase_ssubset hi) ht
    rw [gain,slack,slack] at hx
    linarith only [hy,hx]

end Schrijver.Loop

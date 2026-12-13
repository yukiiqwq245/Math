import Schrijver.ClosedOnly

/-! # The full bound for every proper active set in a connected noncomplete graph -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

theorem proper_slack (he : EvenDegrees G) (hc : G.Preconnected) (hn : ¬CliqueComponents G)
    (hp : Above G p) (hx : ExactSmall p) (hs : S ≠ univ) :
    0 ≤ slack G p S := by
  have hlt : S.card < Fintype.card V := by
    rw [← card_univ]
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hs⟩)
  clear hs
  induction h : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases h0 : S.Nonempty
    · have hd : Descends G p S := by
        by_contra hu
        have ht := (closed_only he hp hx hc hn h0 hu).1
        rw [ht,card_univ] at hlt
        omega
      obtain ⟨T,ht,h1,_⟩ := hd
      apply le_trans _ h1
      apply ih T.card (ht.trans_eq h) (S:=T) <;> first | rfl | omega
    · rw [not_nonempty_iff_eq_empty.mp h0,slack,budget,sum_empty,F_empty he,log_one,sub_zero]

theorem proper_upper (he : EvenDegrees G) (hc : G.Preconnected) (ht : G ≠ ⊤)
    (hs : S ≠ univ) : log (F G S) ≤ budget G hybrid S :=
  sub_nonneg.mp (proper_slack he hc (mt (clique_iff_top hc).mp ht)
    (hybrid_above he) hybrid_low hs)

theorem near_or_strict (he : EvenDegrees G) (hc : G.Preconnected) (hn : ¬CliqueComponents G)
    (hp : Above G price) (hm : ∀ d, 20 ≤ d → Even d → price d < price (d-2))
    (h : ¬0 < slack G price univ) :
    ∃ B W d, DenseBlock G univ B W d ∧ B ∪ W = univ ∧ NearComplete G d ∧ 5 ≤ W.card := by
  by_contra ht
  apply h
  apply strict_descent he hn
  intro S hS
  by_contra hu
  obtain ⟨rfl,B,W,d,hb,hall,hd⟩ := closed_only he hp (fun _ _ => rfl) hc hn hS hu
  have hm' := hm d hd.large hd.even
  by_cases hk : W.card ≤ 4
  · exact hu (hb.thin_move he hp (by have := hd.large; omega) hk hm')
  exact ht ⟨B,W,d,hb,hall,hd,by omega⟩

end Schrijver.Loop

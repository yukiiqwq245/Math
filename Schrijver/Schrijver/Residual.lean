import Schrijver.BlockFour
import Schrijver.Regular

/-! # A necessary obstruction to strict descent in every connected graph -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B : Finset V} {d : ℕ}

structure Residual (G : SimpleGraph V) (p : ℕ → ℝ) (S B : Finset V) (d : ℕ) : Prop
    extends Block G S B d where
  pos : 6 ≤ d
  irreducible : ¬Descends G p S
  dense : d+3 < 3*B.card
  rows : ∀ i ∈ B, (row G S B i).Nonempty

theorem residual (he : EvenDegrees G) (hp : Above G p) (hc : G.Preconnected)
    (hnc : ¬CliqueComponents G) (hs : S.Nonempty) (hn : ¬Descends G p S) :
    ∃ B d, Residual G p S B d := by
  obtain ⟨d,hh⟩ := plateau he hp hs hn
  obtain ⟨B,hb⟩ := hh.block
  obtain ⟨v,hv⟩ := hb.members
  obtain ⟨i,hi⟩ := hb.row_ne hc hnc hv
  have hd := (hb.row_deg he hv hi).2.2
  have h4 : d ≠ 4 := fun h => hn (hb.small_four he hp hc hnc h)
  have he' := hb.even he
  have h6 : 6 ≤ d := by obtain ⟨k,hk⟩ := he'; omega
  refine ⟨B,d,hb,h6,hn,?_,fun _ hx => hb.row_ne hc hnc hx⟩
  have hl := hb.row_cap he hp hn hv
  have h1 := tests hd he'
  have h2 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h3 : 3*((row G S B v).card:ℝ) < 2*d := by
    apply lt_of_mul_lt_mul_right _ (mul_pos h2 (h1.nonneg hd).2).le
    linarith only [mul_le_mul_of_nonneg_left hl h2.le,h1.diff]
  have h4' : 3*(row G S B v).card < 2*d := by exact_mod_cast h3
  have h5 := hb.row_size hv
  omega

theorem residual_strict (he : EvenDegrees G) (hp : Above G p) (hc : G.Preconnected)
    (hnc : ¬CliqueComponents G) (h : ∀ S B d, Residual G p S B d → False) :
    0 < slack G p univ := by
  apply strict_descent he hnc
  intro S hs
  by_contra hn
  obtain ⟨B,d,hb⟩ := residual he hp hc hnc hs hn
  exact h S B d hb

end Schrijver.Loop

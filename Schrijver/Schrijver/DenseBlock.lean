import Schrijver.Deficit
import Schrijver.OuterMove
import Schrijver.Eighteen

/-! # The residual block in arbitrary degree -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}


theorem max_residual (he : EvenDegrees G) (hp : Above G p) (hc : G.Preconnected)
    (hnc : ¬CliqueComponents G) (hs : S.Nonempty) (hn : ¬Descends G p S) :
    ∃ B d, (∀ i ∈ S, size G S i ≤ d) ∧ Residual G p S B d := by
  obtain ⟨d,hh⟩ := plateau he hp hs hn
  obtain ⟨B,hb⟩ := hh.block
  obtain ⟨v,hv⟩ := hb.members
  obtain ⟨i,hi⟩ := hb.row_ne hc hnc hv
  have hd := (hb.row_deg he hv hi).2.2
  have h4 : d ≠ 4 := fun h => hn (hb.small_four he hp hc hnc h)
  have he' := hb.even he
  have h6 : 6 ≤ d := by obtain ⟨k,hk⟩ := he'; omega
  refine ⟨B,d,hh.bound,hb,h6,hn,?_,fun _ hx => hb.row_ne hc hnc hx⟩
  have hl := hb.row_cap he hp hn hv
  have h1 := tests hd he'
  have h2 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h3 : 3*((row G S B v).card:ℝ) < 2*d := by
    apply lt_of_mul_lt_mul_right _ (mul_pos h2 (h1.nonneg hd).2).le
    linarith only [mul_le_mul_of_nonneg_left hl h2.le,h1.diff]
  have h4' : 3*(row G S B v).card < 2*d := by exact_mod_cast h3
  have h5 := hb.row_size hv
  omega


/-- Necessary local data in the absence of a descending move.
All degree and neighbourhood hypotheses are properties of the input graph. -/
structure DenseBlock (G : SimpleGraph V) (S B W : Finset V) (d : ℕ) : Prop
    extends TwinSet G S B W d where
  large : 20 ≤ d
  top : ∀ i ∈ S, size G S i ≤ d
  narrow : 3*W.card ≤ d
  few : 3*deficit G W d ≤ 2*d
  outer : ∀ i ∈ W, (exits G B W i).card ≤ d - deg G i

theorem dense_block (he : EvenDegrees G) (hp : Above G price) (hc : G.Preconnected)
    (hnc : ¬CliqueComponents G) (hs : S.Nonempty) (hn : ¬Descends G price S) :
    ∃ B W d, DenseBlock G S B W d := by
  obtain ⟨B,d,hb,h⟩ := max_residual he hp hc hnc hs hn
  obtain ⟨W,hw⟩ := h.twins he hp
  have hd := h.twenty he hp hc
  have hf : 3*deficit G W d ≤ 2*d :=
    le_of_not_gt (fun hx => hn (hw.deficit_move he hp hd h.dense hx))
  have hk : 3*W.card ≤ d := by have := hw.double_le he; omega
  exact ⟨B,W,d,hw,hd,hb,hk,hf,fun _ hi =>
    le_of_not_gt fun hx => hn (hw.outer_move he hp hd hb hk hi hx)⟩

end Schrijver.Loop

import Schrijver.SmallRow
import Schrijver.RowPairs

/-! # Bounds on the size of a row and the case of maximum degree four -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B : Finset V} {d : ℕ} {w : V}

namespace Block
variable (h : Block G S B d)
include h

theorem row_cap (he : EvenDegrees G) (hp : Above G p) (hn : ¬Descends G p S)
    (hv : v ∈ B) : (row G S B v).card * gap d ≤ alpha d := by
  by_contra! hh
  have hg := h.row_gain he hp hv
  exact hn (descent_one (h.sub hv) (by linarith only [hh,hg] : 0 < gain G p S v))

theorem homogeneous (he : EvenDegrees G) (hv : v ∈ B)
    (hne : (row G S B v).Nonempty)
    (ha : ∀ u ∈ B, row G S B u = row G S B v) :
    B.card ≤ d-2 ∧ 3 ≤ (row G S B v).card := by
  obtain ⟨i,hi⟩ := hne
  have hh : B ⊆ nbr G i := by
    intro j hj
    have hj' : i ∈ row G S B j := by rwa [ha _ hj]
    exact mem_nbr.mpr (mem_near.mp (mem_row.mp hj').1).2.2.symm
  have h1 : B.card ≤ d-2 := (card_le_card hh).trans (h.row_deg he hv hi).2.1
  have h2 := h.row_size hv
  have h3 := (h.row_deg he hv hi).2.2
  exact ⟨h1,by omega⟩

theorem unique_change (he : EvenDegrees G) (hp : Above G p) (hd : 4 ≤ d)
    (hn : ¬Descends G p S) (hu : u ∈ B) (hv : v ∈ B)
    (hne : row G S B u ≠ row G S B v) :
    (row G S B v \ row G S B u).card = 1 := by
  have h1 : ¬2 ≤ (row G S B v \ row G S B u).card :=
    fun ht => hn (h.different he hp hu hv hd ht)
  have h2 : (row G S B v \ row G S B u).card ≠ 0 := by
    intro hh
    exact hne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hh))
      (h.same_size hu hv).le).symm
  omega

theorem small_four (he : EvenDegrees G) (hp : Above G p) (hc : G.Preconnected)
    (hnc : ¬CliqueComponents G) (hd : d = 4) : Descends G p S := by
  subst d
  by_contra hn
  obtain ⟨v,hv⟩ := h.members
  have hg := h.row_cap he hp hn hv
  have h4 := (tests (le_refl 4) (h.even he)).nonneg (le_refl 4)
  have hl : ((row G S B v).card:ℝ) < 2 :=
    lt_of_mul_lt_mul_right (hg.trans_lt four_gap) h4.2.le
  have hm := h.row_ne hc hnc hv
  have hr : (row G S B v).card = 1 := by
    have hp' := card_pos.mpr hm
    have : (row G S B v).card < 2 := by exact_mod_cast hl
    omega
  have ha : ¬∀ u ∈ B, row G S B u = row G S B v := by
    intro heq
    have := (h.homogeneous he hv hm heq).2
    omega
  push Not at ha
  obtain ⟨u,hu,hne⟩ := ha
  have hne' : u ≠ v := fun eq => hne (by rw [eq])
  have h1 := h.row_gain he hp hu
  rw [h.same_size hu hv,hr,Nat.cast_one] at h1
  have h2 := (h.second he hu hv hne').raw he hp le_rfl
  rw [h.unique_change he hp le_rfl hn hu hv hne,Nat.cast_one] at h2
  apply hn
  apply descent_two (v:=v) (h.sub hu)
  have hw := four_win
  have hc' := edge_one (le_refl 4)
  norm_num only [Nat.cast_ofNat] at hc'
  linarith only [hw,hc',h1,h2]

end Block

end Schrijver.Loop

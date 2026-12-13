import Schrijver.Residual
import Schrijver.ThirdGraph

/-! # All remaining maximum-degree rows must coincide -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B : Finset V} {d : ℕ} {w j : V}

namespace Residual
variable (h : Residual G p S B d)
include h

theorem one_change (he : EvenDegrees G) (hp : Above G p) (hu : u ∈ B) (hv : v ∈ B)
    (hne : row G S B u ≠ row G S B v) :
    (row G S B v \ row G S B u).card = 1 :=
  h.toBlock.unique_change he hp (by have := h.pos; omega) h.irreducible hu hv hne

theorem gap_le (he : EvenDegrees G) (hp : Above G p) (hv : v ∈ B) : gap d ≤ alpha d := by
  have hh := h.toBlock.row_cap he hp h.irreducible hv
  have hd : 4 ≤ d := by have := h.pos; omega
  have hg := ((tests hd (h.toBlock.even he)).nonneg hd).2
  have hq : (1:ℝ) ≤ (row G S B v).card := by exact_mod_cast card_pos.mpr (h.rows _ hv)
  exact (le_mul_of_one_le_left hg.le hq).trans hh

theorem second_nn (he : EvenDegrees G) (hp : Above G p)
    (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) :
    0 ≤ gain G p (S.erase u) v := by
  have hd : 4 ≤ d := by have := h.pos; omega
  have hs := h.toBlock.second he hu hv hne
  by_cases hh : row G S B u = row G S B v
  · simpa [hh] using
      hs.raw he hp hd
  · have hb := h.gap_le he hp hu
    linarith only [hb,hs.one he hp hd (h.one_change he hp hu hv hh)]

theorem short_rows (he : EvenDegrees G) (hp : Above G p)
    (hne : ¬UniformRows B (row G S B)) (hv : v ∈ B) :
    (row G S B v).card+1 < B.card := by
  unfold UniformRows at hne
  push Not at hne
  obtain ⟨a,ha,b,hb,hab⟩ := hne
  have hd : 4 ≤ d := by have := h.pos; omega
  have h1 := h.toBlock.row_gain he hp ha
  rw [h.toBlock.same_size ha hv] at h1
  have h2 := (h.toBlock.second he ha hb (fun e => hab (by rw [e]))).one he hp hd
    (h.one_change he hp ha hb hab)
  have ht := tests hd (h.toBlock.even he)
  by_contra! hn
  have hr := h.toBlock.row_size hv
  have hc : (d:ℝ) ≤ 2*(row G S B v).card :=
    by exact_mod_cast (by omega : d ≤ 2*(row G S B v).card)
  have hh := mul_le_mul_of_nonneg_right hc (ht.nonneg hd).2.le
  apply h.irreducible
  apply descent_two (v:=b) (h.toBlock.sub ha)
  linarith only [h1,h2,hh,Deletion.spare hd ht]

theorem same (he : EvenDegrees G) (hp : Above G p) : UniformRows B (row G S B) := by
  by_contra hn
  obtain ⟨a,b,c,j,ht⟩ := triple hn (fun _ hv => h.short_rows he hp hn hv)
    (fun _ hu _ hv => h.one_change he hp hu hv)
  have hh := h.toBlock.third he ht
  have h1 := h.toBlock.row_gain he hp ht.left
  have h2 := h.second_nn he hp ht.left ht.middle ht.first_two
  have h3 := hh.recovers he hp
  have hd : 4 ≤ d := by have := h.pos; omega
  have h4 := ((tests hd (h.toBlock.even he)).nonneg hd).2
  have hc : (1:ℝ) ≤ (row G S B a).card := by exact_mod_cast card_pos.mpr (h.rows _ ht.left)
  have h5 := le_mul_of_one_le_left h4.le hc
  have h6 : slack G p (((S.erase a).erase b).erase c) < slack G p S := by
    unfold gain at h1 h2 h3
    linarith only [h1,h2,h3,h5]
  apply h.irreducible
  exact ⟨_,lt_of_le_of_lt (card_le_card
    ((erase_subset _ _).trans (erase_subset _ _))) (card_erase_lt_of_mem (h.toBlock.sub ht.left)),
      h6.le,fun _ => h6⟩

end Residual

end Schrijver.Loop

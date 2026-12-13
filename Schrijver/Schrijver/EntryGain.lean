import Schrijver.Stage

/-! # Selecting a single angular comparison for the second deletion -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}

namespace Stage

variable {d t : ℕ} (h : Stage G S v d t)
include h

theorem cost_open (he : EvenDegrees G) (hn : (opened G S v).Nonempty) :
    cost G S v + log (H d) ≤
      (∑ i ∈ opened G S v, edgeMoment (intensity G S v i) (opened G S v).card) /
        (opened G S v).card := by
  have hh := cost_subset he (opened_sub G S v) (fun _ hi ho => opened_else hi ho) hn
  have h1 := h.lost
  rwa [h.cap,show d-size G S v = 1 by omega,Nat.add_comm] at hh

theorem cost_closed (he : EvenDegrees G) (hn : opened G S v = ∅) :
    cost G S v + log (H d) ≤ log (H 1) := by
  have hh := cost_le he (basic_subset he (opened_sub G S v) (fun _ hi ho => opened_else hi ho))
  have h1 := h.lost
  rw [h.cap,show d-size G S v = 1 by omega,hn] at hh
  simpa only [prod_empty,mul_one,H] using hh

theorem one_entry (he : EvenDegrees G) (hp : Above G p) (hd : 4 ≤ d) :
    ∃ x b, RowTerm d x b ∧ entry d (opened G S v).card x b ≤ gain G p S v := by
  have h1 := h.bound he hp hd
  have h2 : ((opened G S v).card:ℝ)+t+1 = d := by exact_mod_cast h.eqn
  have h3 : (d:ℝ)-1-(opened G S v).card = t := by linarith only [h2]
  by_cases hn : (opened G S v).Nonempty
  · by_contra! hm
    have h4 := (le_div_iff₀ (show (0:ℝ)<(opened G S v).card by
      exact_mod_cast card_pos.mpr hn)).mp (h.cost_open he hn)
    have hh := sum_lt_sum_of_nonempty hn (fun i hi =>
      hm (intensity G S v i) (coeff G S i) (h.detail hd hi))
    simp only [entry,h3,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
      ← Finset.mul_sum] at hh
    have hh' := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) (opened G S v).card)
    linarith only [hh,h4,hh']
  · have hz := not_nonempty_iff_eq_empty.mp hn
    have hh := h.cost_closed he hz
    have h4 := row_term (D:=d-1) (B:=1) (by omega) (le_refl 1) (by omega) le_rfl
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h4
    refine ⟨_,_,h4,?_⟩
    rw [entry,h3,hz,card_empty,Nat.cast_zero,edge_zero]
    rw [hz,sum_empty] at h1
    linarith only [hh,h1]

theorem raw (he : EvenDegrees G) (hp : Above G p) (hd : 4 ≤ d) :
    t*(beta (d-2)-smallR d)-(log (H (d-t))-log (H d)) ≤ gain G p S v := by
  obtain ⟨_,_,h1,h2⟩ := h.one_entry he hp hd
  exact (entry_bound h1 (by omega) h.eqn).trans h2

theorem one (he : EvenDegrees G) (hp : Above G p) (hd : 4 ≤ d) (ht : t = 1) :
    (alpha d-gap d)/2 < gain G p S v := by
  obtain ⟨_,_,h1,h2⟩ := h.one_entry he hp hd
  exact (one_gain h1 hd (h.even he) (by have := h.eqn; omega)).trans_le h2

theorem many (he : EvenDegrees G) (hp : Above G p) (hd : 4 ≤ d) (ht : 2 ≤ t) :
    alpha d - t*gap d < gain G p S v := by
  obtain ⟨_,_,h1,h2⟩ := h.one_entry he hp hd
  exact (many_gain h1 hd (h.even he) h.eqn ht).trans_le h2

end Stage

end Schrijver.Loop

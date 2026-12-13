import Schrijver.Leaves

/-! # Full-vertex rules including ordinary degree two -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}

theorem clean_lb (he : EvenDegrees G) (hp : Above G p) (hv : v ∈ S)
    (hf : Full G S v) (hc : Clean G S v) : -alpha (deg G v) ≤ gain G p S v := by
  have h1 := full_subset he hp hv hf (N:=∅) (empty_subset _) (fun i hi _ => hc i hi)
  have h2 := all_full_cost he hf (fun i hi => (hc i hi).1)
  rw [sum_empty] at h1
  linarith only [h1,h2]

theorem all_open_rule (he : EvenDegrees G) (hp : Above G p) (hv : v ∈ S)
    (hf : Full G S v) (hn : (opened G S v).Nonempty)
    (hm : ∀ i ∈ near G S v, Full G S i → deg G i ≤ deg G v)
    (hl : ∀ i ∈ opened G S v, size G S i < deg G v) : 0 < gain G p S v := by
  by_cases hd : 4 ≤ deg G v
  · exact full_with_open he hp hv hf hd hn hm hl
  obtain ⟨i,hi⟩ := hn
  have h1 := nontrivial_deg he (near_sym.mp (mem_opened.mp hi).1)
  obtain ⟨m,h⟩ := he v
  exact with_open_two he hp hv hf (by omega) ⟨i,hi⟩ hm hl

theorem all_pair_rule (he : EvenDegrees G) (hp : Above G p) (hu : u ∈ S) (hv : v ∈ S)
    (hne : v ≠ u) (hn : v ∉ near G S u) (hfu : Full G S u) (hfv : Full G S v)
    (heq : deg G u = deg G v) (hcu : Clean G S u) (hcv : Clean G S v)
    (hi : (near G S u ∩ near G S v).Nonempty) :
    0 < gain G p S u + gain G p (S.erase u) v := by
  by_cases hd : 4 ≤ deg G v
  · exact full_pair he hp hu hv hne hn hfu hfv hd heq hcu hcv hi
  have h0 : deg G v = 2 := by
    obtain ⟨i,h⟩ := hi
    have hh := nontrivial_deg he (near_sym.mp (mem_inter.mp h).2)
    obtain ⟨m,h'⟩ := he v
    omega
  have h1 := clean_lb he hp hu hfu hcu
  rw [heq,h0,at_two.1,neg_zero] at h1
  refine add_pos_of_nonneg_of_pos h1 (with_open_two he hp (mem_erase.mpr ⟨hne,hv⟩)
    ((size_same hne hn).trans hfv) h0 (by rwa [opened_after hne hn hcv]) ?_ ?_)
  · intro i h _
    rw [near_same hne hn] at h
    exact (hcv i h).2
  · intro i h
    have h2 := open_lt (mem_opened.mp h).2
    have h3 := (mem_opened.mp h).1
    rw [near_same hne hn] at h3
    exact h2.trans_le (hcv i h3).2

end Schrijver.Loop

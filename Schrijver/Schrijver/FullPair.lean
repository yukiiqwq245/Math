import Schrijver.Common

/-! # The positive total gain of two successive deletions -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}

theorem full_pair (he : EvenDegrees G) (hp : Above G p) (hu : u ∈ S) (hv : v ∈ S)
    (hne : v ≠ u) (hn : v ∉ near G S u) (hfu : Full G S u) (hfv : Full G S v)
    (hd : 4 ≤ deg G v) (heq : deg G u = deg G v) (hcu : Clean G S u) (hcv : Clean G S v)
    (hi : (near G S u ∩ near G S v).Nonempty) :
    0 < gain G p S u + gain G p (S.erase u) v := by
  let N := near G S u ∩ near G S v
  have h1 := full_subset he hp hu hfu (N:=N) inter_subset_left
    (fun i hi _ => hcu i hi)
  rw [heq] at h1
  have h2 := full_subset he hp (mem_erase.mpr ⟨hne,hv⟩) ((size_same hne hn).trans hfv)
    (N:=N) (by rw [near_same hne hn]; exact inter_subset_right)
    (by
      intro i hi ho
      have h3 : i ∉ opened G (S.erase u) v := by rwa [opened_after hne hn hcv]
      have fo := opened_else hi h3
      rw [near_same hne hn] at hi
      exact ⟨fo,(hcv i hi).2⟩)
  have h3 := all_full_cost he hfu (fun i hi => (hcu i hi).1)
  rw [heq] at h3
  have h4 := after_cost he hne hn hfv hd hcv hi
  have h5 : (N.card:ℝ) * (smallR (deg G v)-beta (deg G v)) ≤
      (∑ i ∈ N, (coeff G S i-beta (deg G v))) +
        ∑ i ∈ N, (coeff G (S.erase u) i-beta (deg G v)) := by
    rw [← sum_add_distrib,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum ?_
    intro i hi
    obtain ⟨hiu,hiv⟩ := mem_inter.mp hi
    obtain ⟨hf,hb⟩ := hcv i hiv
    rw [coeff_full hf, coeff_after he hf hiu]
    linarith only [sum_mono (nontrivial_deg he hiu) hb (he i) (he v)]
  unfold N at *
  linarith only [h1,h2,h3,h4,h5]

end Schrijver.Loop

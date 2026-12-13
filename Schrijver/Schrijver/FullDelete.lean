import Schrijver.FullBudget

/-! # Single deletion when a maximum full vertex has an open neighbour -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}

theorem full_open_piece {d t : ℕ} (hd : 4 ≤ d) (he : Even d)
    (ht : 2 ≤ t) (hu : t ≤ d) (hi : i ∈ opened G S v) (hs : size G S i < d) :
    alpha d + log (angular t t (intensity G S v i)) < t*(coeff G S i - beta d) := by
  obtain ⟨h1,h2⟩ := mem_opened.mp hi
  have h3 := size_pos h1
  have h4 := open_lt h2
  have h5 : d-1+1 = d := by omega
  have h := all_full_open (D:=d-1) (B:=deg G i-1) (t:=t) (by omega)
    (by rwa [h5]) h3 (by omega) (by omega) ht (by omega)
  rw [h5,W] at h
  rw [intensity_formula (a:=deg G i-1) h1 (by omega),coeff_open h2]
  linarith only [h]

theorem full_with_open (he : EvenDegrees G) (hp : Above G p) (hv : v ∈ S)
    (hf : Full G S v) (hd : 4 ≤ deg G v) (hn : (opened G S v).Nonempty)
    (hm : ∀ i ∈ near G S v, Full G S i → deg G i ≤ deg G v)
    (hl : ∀ i ∈ opened G S v, size G S i < deg G v) : 0 < gain G p S v := by
  have h := full_subset he hp hv hf (opened_sub G S v)
    (fun i hi h' => ⟨opened_else hi h', hm i hi (opened_else hi h')⟩)
  have ht := card_pos.mpr hn
  by_cases hc : (opened G S v).card = 1
  · have hc' := single_cost he hf hc
    have hx := (max_lt_iff.mp (pairs hd (he v)).1).1
    have hn' := sum_nonneg (s:=opened G S v) (f:=coeff G S)
      (fun _ hi => coeff_open_nn (mem_opened.mp hi).1 (mem_opened.mp hi).2)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hc,Nat.cast_one] at h
    linarith only [h,hc',hx,hn']
  · have hu : (opened G S v).card ≤ deg G v :=
      (card_le_card (opened_sub G S v)).trans_eq hf
    have hc' := cost_subset he (opened_sub G S v) (fun _ hi hm' => opened_else hi hm') hn
    rw [show size G S v = deg G v from hf,Nat.sub_self,zero_add] at hc'
    have ht' : (0:ℝ) < (opened G S v).card := by exact_mod_cast ht
    replace hc' := (le_div_iff₀ ht').mp hc'
    have hh := sum_lt_sum_of_nonempty hn
      (fun i hi => full_open_piece hd (he v) (by omega : 2 ≤ (opened G S v).card) hu hi (hl i hi))
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum] at hh
    apply lt_of_lt_of_le _ h
    apply pos_of_mul_pos_left _ ht'.le
    linarith only [hh,hc']

end Schrijver.Loop

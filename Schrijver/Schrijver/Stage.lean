import Schrijver.Row
import Schrijver.Many

/-! # The configuration after deleting one vertex of the clique -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}

def intact (G : SimpleGraph V) (S : Finset V) (v : V) := near G S v \ opened G S v

@[simp] theorem mem_intact : i ∈ intact G S v ↔ i ∈ near G S v ∧ Full G S i := by
  by_cases h : i ∈ near G S v <;> simp [intact,h]

theorem split_card (G : SimpleGraph V) (S : Finset V) (v : V) :
    (opened G S v).card + (intact G S v).card = size G S v := by
  rw [intact,add_comm]
  exact card_sdiff_add_card_eq_card (opened_sub _ _ _)

theorem split_coeff (G : SimpleGraph V) (S : Finset V) (v : V) :
    ∑ i ∈ near G S v, coeff G S i =
      (∑ i ∈ intact G S v, coeff G S i) + ∑ i ∈ opened G S v, coeff G S i :=
  (sum_sdiff (opened_sub G S v)).symm

structure Stage (G : SimpleGraph V) (S : Finset V) (v : V) (d t : ℕ) : Prop where
  mem : v ∈ S
  cap : deg G v = d
  lost : size G S v + 1 = d
  count : (intact G S v).card = t
  high : ∀ i ∈ intact G S v, deg G i ≤ d-2
  low : ∀ i ∈ opened G S v, size G S i < d

variable {d t : ℕ}

theorem intact_sum (he : EvenDegrees G) (hd : 4 ≤ d) (he' : Even d)
    (hh : ∀ i ∈ intact G S v, deg G i ≤ d-2) :
    (intact G S v).card * beta (d-2) ≤ ∑ i ∈ intact G S v, coeff G S i := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨hm,hf⟩ := mem_intact.mp hi
  rw [coeff_full hf]
  exact beta_mono (nontrivial_deg he hm) (hh i hi) (he _) (prev_even hd he').2

namespace Stage
variable (h : Stage G S v d t)
include h

theorem eqn : (opened G S v).card + t + 1 = d := by
  rw [← h.count,split_card,h.lost]

theorem even (he : EvenDegrees G) : Even d := by rw [← h.cap]; exact he v

theorem detail (hd : 4 ≤ d) (hi : i ∈ opened G S v) :
    RowTerm d (intensity G S v i) (coeff G S i) := by
  obtain ⟨hh,hf⟩ := mem_opened.mp hi
  have h1 := open_lt hf
  have h2 := size_pos hh
  have h3 := h.low i hi
  rw [intensity_formula (a:=deg G i-1) hh (by omega),coeff_open hf]
  have h4 := row_term (D:=d-1) (B:=deg G i-1) (by omega) h2 (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h4

theorem bound (he : EvenDegrees G) (hp : Above G p) (hd : 4 ≤ d) :
    lastPrice d + t*beta (d-2) + (∑ i ∈ opened G S v, coeff G S i) - cost G S v ≤
      gain G p S v := by
  have h0 := gain_lb hp h.mem
  have hl := h.lost
  rw [h.cap,term,if_neg (by omega : size G S v ≠ d), split_coeff] at h0
  have h1 := intact_sum he hd (h.even he) h.high
  rw [h.count] at h1
  rw [lastPrice,show d-1 = size G S v by omega]
  rw [show d-1 = size G S v by omega] at h0
  linarith only [h0,h1]

end Stage

end Schrijver.Loop

import Schrijver.Hybrid

/-! # Arbitrary prices above the auxiliary bound in higher degrees -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

theorem small_order (hm : 6 ≤ d) (he : Even d) (hd : d ≤ 18) :
    price d < price (d-2) := by
  by_cases hu : d ≤ 12
  · rw [← potential_price he hu,← potential_price (prev_even (by omega) he).2 (by omega)]
    exact potential_order hm he
  obtain ⟨m,hm⟩ := he
  have hl : d = 14 ∨ d = 16 ∨ d = 18 := by omega
  rcases hl with rfl | rfl | rfl
  · exact prices14.2.2.2.1
  · exact (grade16 tab16).2.2
  · exact (grade18 tab18 tab16).2.2

theorem TwinSet.fixed_fourteen (h : TwinSet G S B W 14) (he : EvenDegrees G)
    (hx : ExactSmall p) (hl : 4 ≤ B.card) (hk : 5 ≤ W.card) : Descends G p S := by
  obtain ⟨_,_,h0,_,_,h3⟩ := prices14
  refine h.exact_partial he hx (by decide) (Q₀:=adjusted)
    (by decide : 1 ≤ 4) hl hk (by decide) h0.le ?_ ?_
  · intro i hi
    obtain ⟨_,ha,hb⟩ := h.capacities he hi
    have hh := prev14 (hl.trans ha) hb (he i)
    push_cast
    linarith only [hh,h3]
  intro U hU hc
  rw [← hc]
  exact h.precise he hU (card_pos.mp (by omega))

theorem TwinSet.fixed16 (h : TwinSet G S B W 16) (he : EvenDegrees G) (ho : ExactSmall p)
    (hl : 7 ≤ B.card) (hk : 5 ≤ W.card) : Descends G p S := by
  have hx := tab16
  have h0 := (grade16 hx).2.1
  refine h.exact_improved he ho (by decide) (by omega) (by decide : 2 ≤ 7) hl hk
    (by decide) h0.le ?_
  intro i hi
  obtain ⟨_,ha,hb⟩ := h.capacities he hi
  have hh := d16k5 hx (hl.trans ha) hb (he i)
  push_cast
  linarith only [hh]

theorem TwinSet.fixed18 (h : TwinSet G S B W 18) (he : EvenDegrees G) (ho : ExactSmall p)
    (hl : 7 ≤ B.card) (hk : 5 ≤ W.card) : Descends G p S := by
  have hx := tab18
  have hy := tab16
  have h0 := (grade18 hx hy).2.1
  by_cases hk' : 6 ≤ W.card
  · refine h.exact_improved he ho (by decide) (by omega) (by decide : 2 ≤ 7) hl hk'
      (by decide) h0.le ?_
    intro i hi
    obtain ⟨_,ha,hb⟩ := h.capacities he hi
    have hh := d18k6 hx hy (hl.trans ha) hb (he i)
    push_cast
    linarith only [hh]
  have ht := h.total
  refine h.exact_improved he ho (by decide) (by omega) (by decide : 2 ≤ 14) (by omega)
    hk (by decide) h0.le ?_
  intro i hi
  obtain ⟨_,ha,hb⟩ := h.capacities he hi
  have hh := d18k5 hx hy (by omega : 13 ≤ deg G i) hb (he i)
  push_cast
  linarith only [hh]


theorem Residual.small_cutoff (h : Residual G p S B d) (he : EvenDegrees G)
    (hp : Above G p) (hx : ExactSmall p) : 20 ≤ d := by
  have hm := h.pos
  have hb := h.dense
  have hd := h.toBlock.even he
  obtain ⟨a,ha⟩ := hd
  by_contra! ht
  have hu : d ≤ 18 := by omega
  obtain ⟨W,hw⟩ := h.twins he hp
  apply h.irreducible
  by_cases hk : W.card ≤ 4
  · exact hw.exact_thin he hp (by omega) hk (hx _ hu).ge
      (by rw [hx _ (by omega : d-2 ≤ 18)]; exact small_order hm ⟨a,ha⟩ hu)
  have hh : 5 ≤ W.card := by omega
  by_cases h12 : d ≤ 12
  · exact hw.short he hp hm h12 (by omega) (by omega)
  have hl : d = 14 ∨ d = 16 ∨ d = 18 := by omega
  rcases hl with rfl | rfl | rfl
  · exact hw.fixed_fourteen he hx (by omega) hh
  · exact hw.fixed16 he hx (by omega) hh
  · exact hw.fixed18 he hx (by omega) hh

end Schrijver.Loop

import Schrijver.TwoMore
import Schrijver.ThinMove
import Schrijver.Twins14

/-! # The two degree reductions in terms of the tournament counts -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}


theorem TwinSet.deg16 (h : TwinSet G S B W 16) (he : EvenDegrees G) (hp : Above G price)
    (hl : 7 ≤ B.card) (hx : listed 16 N17) : Descends G price S := by
  obtain ⟨_,h0,h1⟩ := grade16 hx
  by_cases hk : W.card ≤ 4
  · exact h.thin_move he hp (by decide) hk h1
  refine h.improved_uniform he (by omega) (by decide : 2 ≤ 7) hl (by omega : 5 ≤ W.card)
    (by decide) h0.le ?_
  intro i hi
  obtain ⟨_,ha,hb⟩ := h.capacities he hi
  have hh := d16k5 hx (hl.trans ha) hb (he i)
  push_cast
  linarith only [hh]

theorem TwinSet.deg18 (h : TwinSet G S B W 18) (he : EvenDegrees G) (hp : Above G price)
    (hl : 7 ≤ B.card) (hx : listed 18 N19) (hy : listed 16 N17) : Descends G price S := by
  obtain ⟨_,h0,h1⟩ := grade18 hx hy
  by_cases hk : W.card ≤ 4
  · exact h.thin_move he hp (by decide) hk h1
  by_cases hk' : 6 ≤ W.card
  · refine h.improved_uniform he (by omega) (by decide : 2 ≤ 7) hl hk'
      (by decide) h0.le ?_
    intro i hi
    obtain ⟨_,ha,hb⟩ := h.capacities he hi
    have hh := d18k6 hx hy (hl.trans ha) hb (he i)
    push_cast
    linarith only [hh]
  have ht := h.total
  refine h.improved_uniform he (by omega) (by decide : 2 ≤ 14) (by omega)
    (by omega : 5 ≤ W.card) (by decide) h0.le ?_
  intro i hi
  obtain ⟨_,ha,hb⟩ := h.capacities he hi
  have hh := d18k5 hx hy (by omega : 13 ≤ deg G i) hb (he i)
  push_cast
  linarith only [hh]

theorem Residual.eighteen_if (h : Residual G price S B d) (he : EvenDegrees G)
    (hp : Above G price) (hc : G.Preconnected) (hx : listed 16 N17) : 18 ≤ d := by
  have ht := h.sixteen he hp hc
  obtain ⟨k,hk⟩ := h.toBlock.even he
  by_contra! ht'
  have hd : d = 16 := by omega
  clear hk
  subst d
  obtain ⟨W,hw⟩ := h.twins he hp
  exact h.irreducible (hw.deg16 he hp (by have := h.dense; omega) hx)

theorem Residual.twenty_if (h : Residual G price S B d) (he : EvenDegrees G)
    (hp : Above G price) (hc : G.Preconnected) (hx : listed 18 N19) (hy : listed 16 N17) :
    20 ≤ d := by
  have ht := h.eighteen_if he hp hc hy
  obtain ⟨k,hk⟩ := h.toBlock.even he
  by_contra! ht'
  have hd : d = 18 := by omega
  clear hk
  subst d
  obtain ⟨W,hw⟩ := h.twins he hp
  exact h.irreducible (hw.deg18 he hp (by have := h.dense; omega) hx hy)

end Schrijver.Loop

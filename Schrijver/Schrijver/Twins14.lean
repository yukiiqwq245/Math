import Schrijver.Price14
import Schrijver.FourCopies

/-! # The twin configurations in degree fourteen -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

theorem TwinSet.three (h : TwinSet G S B W d) (he : EvenDegrees G)
    (hc : G.Preconnected) (ht : W.card = 3)
    (hd : 4 ≤ d) (hf : price d ≤ price (d-2)) : Descends G price S := by
  have h0 := h.tri_gain he hc ht hd hf
  have hs := (h.missing he hc ht).1
  have hn := card_pos.mpr (h.members.mono h.toBlock.sub)
  have hz : slack G price ∅ < slack G price S := by
    rw [hs,show slack G price ∅ = 0 by simp [slack,budget,F_empty he]]
    exact h0
  exact ⟨∅,by simpa using hn,hz.le,fun _ => hz⟩

theorem prev14 {a : ℕ} (ha : 4 ≤ a) (hu : a ≤ 12) (ha' : Even a) :
    adjusted 14 4 12 ≤ adjusted 14 4 a := by
  have hh := four_order ha hu le_rfl ha' (by decide)
  have h1 := mul_le_mul_of_nonneg_right (corr_order (by omega : 2 ≤ a) hu
    (by decide : 12 ≤ 14)) (show 0 ≤ savings 4 from sum_nonneg (fun _ _ => by positivity))
  rw [adjusted,adjusted,Q,Q,surplus,surplus,surplus,
    potential_price (by decide : Even 12) le_rfl,potential_price ha' hu]
  linarith only [hh,h1]

theorem TwinSet.fourteen (h : TwinSet G S B W 14) (he : EvenDegrees G) (hc : G.Preconnected)
    (hl : 4 ≤ B.card) : Descends G price S := by
  obtain ⟨_,_,h0,h1,h2,h3⟩ := prices14
  have h4 := h.total
  by_cases hk : 5 ≤ W.card
  · refine h.uniform_move he (by decide : 1 ≤ 4) hl hk (by decide) h0.le ?_
    intro i hi
    obtain ⟨_,ha,hb⟩ := h.capacities he hi
    have hh := prev14 (hl.trans ha) hb (he i)
    push_cast
    linarith only [hh,h3]
  by_cases hk' : W.card = 3
  · exact h.three he hc hk' (by decide) h1.le
  have hk4 : W.card = 4 := by have := h.size_bound; omega
  refine h.uniform_move he (by decide : 1 ≤ 11) (by omega) hk4.ge (by decide) h0.le ?_
  intro i hi
  obtain ⟨_,ha,hb⟩ := h.capacities he hi
  have ha12 : deg G i = 12 := by obtain ⟨k,hk⟩ := he i; omega
  rw [ha12]
  push_cast
  linarith only [h2]

theorem Residual.sixteen (h : Residual G price S B d) (he : EvenDegrees G)
    (hp : Above G price) (hc : G.Preconnected) : 16 ≤ d := by
  have ht := h.high he hp hc
  obtain ⟨k,hk⟩ := h.toBlock.even he
  by_contra! ht'
  have hd : d = 14 := by omega
  clear hk
  subst d
  obtain ⟨W,hw⟩ := h.twins he hp
  have hl : 4 ≤ B.card := by have := h.dense; omega
  exact h.irreducible (hw.fourteen he hc hl)

end Schrijver.Loop

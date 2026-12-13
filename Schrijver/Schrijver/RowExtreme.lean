import Schrijver.Slide

/-! # The simultaneous maximum and normalized minimum for balanced rows -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}

theorem Board.adjust (h : Board G B W) (ht : balancedRows W t)
    (hc : Match W B.card t r) (he : ∀ i ∈ B, t i = m) (hm : 2 ≤ m)
    (p : Move W t r u v) :
    count G r ≤ count G (slide u v r) ∧
    normal W B.card r * count G (slide u v r) ≤
      normal W B.card (slide u v r) * count G r := by
  have ho (i : V) (hi : i ∈ B) : others u v i :=
    ⟨fun e => disjoint_left.mp h.sep hi (e.symm ▸ p.hi),
      fun e => disjoint_left.mp h.sep hi (e.symm ▸ p.lo)⟩
  have hh := h.twins p.hi p.lo p.ne
  have hd : deg G v = B.card := by rw [deg,h.row _ p.lo]
  have hl : r u = r u - 1 + 1 := by have := p.above; omega
  have hu : r u - 1 < deg G v := by rw [hd]; have := hc.cap u p.hi; omega
  have hx (i) (hi : i ∈ nbr G v) : slide u v r i = m := by
    rw [h.row _ p.lo] at hi
    rw [slide_other _ (ho _ hi),hc.same i (disjoint_left.mp h.sep hi),he _ hi]
  have hy : ∀ x ∈ nbr G v, ∀ y ∈ nbr G v, x ≠ y → Twins (cutPair G u v) x y := by
    rw [h.row _ p.lo]
    exact fun _ hx _ hy hne => h.stay p.hi p.lo hx hy hne
  obtain ⟨h1,h2⟩ := hh.two_sided hl rfl (slide_left r u v) (slide_right r p.ne)
    (p.comparison ht) hu (fun _ hi => (slide_other _ hi).symm)
    (h.independent p.hi p.lo) hm hx hy
  refine ⟨h1,?_⟩
  have h3 : normal (W \ {u,v}) B.card (slide u v r) = normal (W \ {u,v}) B.card r := by
    apply prod_congr rfl
    intro i hi
    rw [slide_other _ (away_pair hi).2]
  rw [hd,← hl] at h2
  rw [normal_split p.hi p.lo p.ne _ r,normal_split p.hi p.lo p.ne _ (slide u v r),
    h3,slide_left,slide_right _ p.ne]
  have h4 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ normal (W \ {u,v}) B.card r from prod_nonneg fun _ _ => by positivity)
  linarith only [h4]

theorem Board.extremal (h : Board G B W) (ht : balancedRows W t)
    (hcap : ∀ i ∈ W, t i ≤ B.card) (he : ∀ i ∈ B, t i = m) (hm : 2 ≤ m)
    (hr : Match W B.card t r) :
    count G r ≤ count G t ∧
    normal W B.card r * count G t ≤ normal W B.card t * count G r := by
  induction hs : distance W r t using Nat.strong_induction_on generalizing r with
  | h n ih =>
    by_cases h0 : r = t
    · subst r; exact ⟨le_rfl,le_rfl⟩
    obtain ⟨u,v,p⟩ := hr.step h0
    have hn := p.update hr hcap
    obtain ⟨ha,hb⟩ := h.adjust ht hr he hm p
    obtain ⟨hc,hd⟩ := ih _ (p.drop.trans_eq hs) hn rfl
    refine ⟨ha.trans hc,?_⟩
    apply le_of_mul_le_mul_left _ (normal_pos hn.cap)
    linarith only [mul_le_mul_of_nonneg_left hd (normal_pos hr.cap).le,
      mul_le_mul_of_nonneg_left hb (normal_pos hcap).le]

end Schrijver.Transfer

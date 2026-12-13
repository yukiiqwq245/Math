import Schrijver.ScoreRest

/-! # Both comparisons for independent twins with equal-score twin neighbours -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}

variable {m : ℕ}

theorem other_nbr (hn : ¬G.Adj u v) (hi : i ∈ nbr G v) : others u v i :=
  ⟨fun h => hn (h ▸ (mem_nbr.mp hi).symm),(mem_nbr.mp hi).ne'⟩

theorem smooth (hn : ¬ G.Adj u v) (hm : 2 ≤ m) (he : ∀ i ∈ nbr G v, r i = m)
    (hc : ∀ x ∈ nbr G v, ∀ y ∈ nbr G v, x ≠ y → Twins (cutPair G u v) x y) (a b : ℕ) :
    Smooth (nbr G v) a b (weight G u v r) := by
  intro P hp z hz
  have h2 (i) (hi : i ∈ nbr G v) : 2 ≤ r i := (he i hi).symm ▸ hm
  rw [remaining_count hn h2,remaining_count hn h2]
  have hx := (mem_family.mp hp).1.1
  obtain ⟨h1,h2,h3,h4⟩ := send_scores hz hx
  obtain ⟨⟨ht,_⟩,hs,hs',_⟩ := source_iff.mp hz
  have ht' := hx ht
  have ha := other_nbr hn ht'
  have hb := other_nbr hn hs
  have H := hc z.1 ht' z.2 hs (fun he => hs' (he ▸ ht))
  refine H.balance (a:=m-1) (b:=m-2) ?_ ?_ ?_ ?_ (by omega) ?_
  · rw [active_left ha,he _ ht',h1]; omega
  · rw [active_left hb,he _ hs,h2]
  · rw [active_left ha,he _ ht',h3]
  · rw [active_left hb,he _ hs,h4]; omega
  intro i hi
  rw [remaining,remaining,send_still hi]

/-- Two-sided comparison. The first inequality compares labelled counts
and the second compares the counts relative to independent binomial rows. -/
theorem Twins.two_sided (h : Twins G u v) {s : V → ℕ} (hu : r u = a+1) (hv : r v = b)
    (hu' : s u = a) (hv' : s v = b+1) (hab : b ≤ a) (ha : a < deg G v)
    (ho : ∀ i, others u v i → r i = s i)
    (hn : ¬ G.Adj u v) (hm : 2 ≤ m) (he : ∀ i ∈ nbr G v, s i = m)
    (hc : ∀ x ∈ nbr G v, ∀ y ∈ nbr G v, x ≠ y → Twins (cutPair G u v) x y) :
    count G r ≤ count G s ∧
    ((deg G v).choose (a+1):ℝ) * (deg G v).choose b * count G s ≤
      ((deg G v).choose a:ℝ) * (deg G v).choose (b+1) * count G r := by
  refine ⟨h.balance hu hv hu' hv' hab ho,?_⟩
  rw [h.split r,h.split s,weight_off (G:=G) ho,hu,hv,hu',hv']
  exact spread_ge hab ha (weight_exchange _ _ _ _ _ _) (smooth hn hm he hc _ _)
    (weight_nn _ _ _ _)

end Schrijver.Transfer

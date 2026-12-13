import Schrijver.Components

/-! # Conjecture B for all finite graphs of even degrees at most two

On a preconnected two-regular graph a single oriented edge fixes all
of the other edges. The general component reduction includes isolated
vertices, and yields strictness as soon as some component is not complete.
-/
noncomputable section
open Finset
open scoped Classical
namespace Schrijver

variable {V : Type} [Fintype V] {G : SimpleGraph V}

def reverse (p : EO G) : EO G := by
  refine ⟨fun i => nbr G i \ p.val i, ⟨?_,?_⟩,?_⟩
  · intro i j
    simp only [mem_sdiff,mem_nbr]
    constructor
    · intro e
      exact ((p.property.1.cover i j).mp e).elim
        (fun z => Or.inr ⟨e.symm,p.property.1.disjoint i j z⟩)
        (fun z => Or.inl ⟨e,p.property.1.disjoint j i z⟩)
    · exact fun e => e.elim (·.1) (fun z => z.1.symm)
  · intro i j h h'
    obtain ⟨e,h₁⟩ := mem_sdiff.mp h
    exact ((p.property.1.cover i j).mp (mem_nbr.mp e)).elim h₁ (mem_sdiff.mp h').2
  · intro i
    rw [card_sdiff_of_subset (p.property.1.sub i), ← deg]
    have := p.property.2 i
    omega

theorem two_le_epsilon (p : EO G) {i j : V} (e : G.Adj i j) : 2 ≤ epsilon G := by
  have hn : p ≠ reverse p := by
    intro he
    have q : j ∈ p.val i ↔ j ∈ (reverse p).val i := by
      exact Iff.of_eq (congrArg (fun u : EO G => j ∈ u.val i) he)
    change j ∈ p.val i ↔ j ∈ nbr G i \ p.val i at q
    rw [mem_sdiff, mem_nbr, and_iff_right e] at q
    exact iff_not_self q
  rw [epsilon_card]
  simpa only [card_pair hn,card_univ] using (card_le_univ ({p,reverse p} : Finset (EO G)))

theorem row_agree (p q : EO G) {i j : V} (e : G.Adj i j)
    (hi : deg G i = 2) (hj : j ∈ p.val i ↔ j ∈ q.val i) : p.val i = q.val i := by
  have hcard (r : EO G) : (r.val i).card = 1 := by
    have := r.property.2 i; omega
  by_cases hc : j ∈ p.val i
  · have hs (r : EO G) (hr : j ∈ r.val i) : {j} = r.val i :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr hr) (by simp [hcard r])
    exact (hs p hc).symm.trans (hs q (hj.mp hc))
  · have hs (r : EO G) (hr : j ∉ r.val i) : r.val i = (nbr G i).erase j := by
      apply eq_of_subset_of_card_le
      · intro x hx
        exact mem_erase.mpr ⟨by rintro rfl; exact hr hx,r.property.1.sub _ hx⟩
      · rw [card_erase_of_mem (mem_nbr.mpr e), ← deg, hi, hcard]
    exact (hs p hc).trans (hs q (mt hj.mpr hc)).symm

theorem two_regular_bound (hc : G.Preconnected) (hd : ∀ i, deg G i = 2)
    {i j : V} (e : G.Adj i j) : epsilon G ≤ 2 := by
  let code : EO G → Bool := fun p => decide (j ∈ p.val i)
  have hinj : Function.Injective code := by
    intro p q he
    have hin : j ∈ p.val i ↔ j ∈ q.val i := by
      simpa [code] using he
    apply Subtype.ext
    funext k
    have path := (G.reachable_iff_reflTransGen i k).mp (hc i k)
    induction path with
    | refl => exact row_agree p q e (hd i) hin
    | @tail u v _ a ih =>
      apply row_agree p q a.symm (hd v)
      rw [p.property.1.reverse a.symm,q.property.1.reverse a.symm,ih]
  rw [epsilon_card]
  simpa using Fintype.card_le_of_injective code hinj

theorem two_le_tournament_three : 2 ≤ tournament 3 :=
  two_le_epsilon (cyclicEO 1) (i:=0) (j:=1) (by simp [K, SimpleGraph.top_adj])

theorem factor_two_pow {n : ℕ} (hn : 3 < n) : (2:ℝ) < factor 2 ^ n := by
  have h3 : (2:ℝ) ≤ factor 2 ^ (2+1) := by
    rw [factor_pow]
    exact_mod_cast two_le_tournament_three
  have hf : 1 < factor 2 := by
    by_contra! ht
    have hu := pow_le_pow_left₀ (factor_nonneg 2) ht 3
    norm_num at hu h3
    linarith
  exact lt_of_le_of_lt h3 (pow_lt_pow_right₀ hf hn)

theorem conn_deg_two (hc : G.Preconnected) (hne : G ≠ ⊤)
    (ev : EvenDegrees G) (hd : ∀ i, deg G i ≤ 2) :
    ∀ i, deg G i = 2 := by
  intro i
  obtain ⟨k,hk⟩ := ev i
  have hm := hd i
  have hp : 0 < deg G i := by
    by_contra! he
    have hi : G.degree i = 0 := by rw [← deg_eq_degree]; omega
    apply hne
    ext x y
    have eq (x : V) : i = x := by
      by_contra hx
      exact SimpleGraph.not_reachable_of_left_degree_zero hx hi (hc i x)
    rw [← eq x, ← eq y]
    simp
  omega

theorem strict_of_degree_two (hc : G.Preconnected) (hne : G ≠ ⊤)
    (ev : EvenDegrees G) (hd : ∀ i, deg G i ≤ 2) : (epsilon G : ℝ) < target G := by
  have hh := conn_deg_two hc hne ev hd
  have hn : 3 < Fintype.card V := by
    by_contra! h
    apply hne
    refine complete_of_deg fun i => ?_
    have h0 := deg_lt G i
    have := hh i
    omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (nbr G i).card by rw [← deg, hh]; norm_num)
  have up := two_regular_bound hc hh (mem_nbr.mp hj)
  simp only [target, hh, prod_const, card_univ]
  exact lt_of_le_of_lt (by exact_mod_cast up) (factor_two_pow hn)

theorem sharp_degree_two (ev : EvenDegrees G) (hd : ∀ i, deg G i ≤ 2) : Sharp G := by
  refine by_components (fun _ _ H => ∀ i, deg H i ≤ 2) ?_ ?_ ev hd
  · intro _ _ _ _ _ h x i; rw [h.deg_part]; exact x _
  · intro W _ H hc ee dd
    by_cases ht : H = ⊤
    · subst H; exact sharp_complete W
    · have h := strict_of_degree_two hc ht ee dd
      exact ⟨h.le,iff_of_false h.ne (mt (clique_iff_top hc).mp ht)⟩

end Schrijver

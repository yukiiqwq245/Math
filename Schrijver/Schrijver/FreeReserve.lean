import Schrijver.PairSplit

/-! # Free ends remaining after the first step -/
noncomputable section
namespace Schrijver.Network
open Real Finset Port
open scoped Classical

variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
  {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}


variable {W : Finset V}

def links (g : A → V) (E : Finset A) (p : A → A) (u j : V) :=
  (atRow g E u).filter (fun b => g (p b) = j)

omit [Fintype V] in
theorem link_mono (g : A → V) (p : A → A) (u j : V) (h : T ⊆ E) :
    links g T p u j ⊆ links g E p u j :=
  filter_subset_filter _ (filter_subset_filter _ h)

/-- There are at least l additional free ends at each active vertex.
Only multiplicities into the specified target matter. -/
structure Ready (g : A → V) (c : V → ℕ) (p : A → A) (E : Finset A)
    (W : Finset V) (i j : V) (l z : ℕ) : Prop extends Paired p E where
  start : i ∈ W
  target : j ∈ W
  live : ∀ b ∈ E, g b ∈ W
  free : ∀ u ∈ W, occ g E u + l + marks i j u ≤ c u
  mult : ∀ u ∈ W, u ≠ j → (links g E p u j).card ≤ z

namespace Ready
variable (h : Ready g c p E W i j l z)
include h

omit [Fintype V] in
theorem here : occ g E i + l + 1 + unitAt j i ≤ c i := by
  have hh := h.free _ h.start
  simp only [marks,unit_same] at hh
  omega

omit [Fintype V] in
theorem advance (hb : b ∈ atRow g E i) :
    Ready g (reduce c i) p (rest p E b) W (g (p b)) j l z := by
  obtain ⟨hb,hg⟩ := mem_row.mp hb
  refine ⟨h.toPaired.smaller b,h.live _ ((h.closed _).mpr hb),h.target,
    fun _ hx => h.live _ (mem_sdiff.mp hx).1,?_,?_⟩
  · intro u hu
    have hh := h.free u hu
    have hs := h.toPaired.subtract hb g u
    rw [hg] at hs
    simp only [marks,reduce] at hh hs ⊢
    omega
  · exact fun u hu hn => (card_le_card (link_mono _ _ _ _ sdiff_subset)).trans (h.mult u hu hn)

end Ready

def capLoop (l : ℕ) : ℝ := 1/((l:ℝ)+1)
def capLink (l z : ℕ) : ℝ := z/(((l:ℝ)+z)*(l+1))
def rate (l z : ℕ) (i j : V) := if i = j then capLoop l else capLink l z

theorem cap_nonneg (l z : ℕ) : 0 ≤ capLink l z := by unfold capLink; positivity

theorem cap_gap (hl : 1 ≤ l) (z : ℕ) : capLink l z ≤ capLoop l := by
  have hp : 0 < (l:ℝ) := by exact_mod_cast hl
  rw [capLink,capLoop,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem cap_balance (hl : 1 ≤ l) (z : ℕ) :
    (z:ℝ)*(capLoop l-capLink l z) = l*capLink l z := by
  have hp : 0 < (l:ℝ) := by exact_mod_cast hl
  rw [capLink,capLoop]
  field_simp
  ring

omit [Fintype V] in
theorem rate_le (hl : 1 ≤ l) (z : ℕ) (i j : V) : rate l z i j ≤ capLoop l := by
  unfold rate
  split
  · exact le_rfl
  · exact cap_gap hl z

end Schrijver.Network

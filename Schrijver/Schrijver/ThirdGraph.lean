import Schrijver.Triple
import Schrijver.RowPairs
import Schrijver.ThirdGain

/-! # A common missing entry produces the third configuration -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B : Finset V} {d : ℕ} {w : V}

namespace Block
variable (h : Block G S B d)
include h

theorem leave (hu : u ∈ B) (_hv : v ∈ B) (_hne : u ≠ v) {j : V}
    (hj : row G S B v \ row G S B u = {j}) :
    j ∈ row G S B v ∧ j ∉ near G S u ∧
      ∀ i ∈ near G S v, i ≠ u → i ≠ j → i ∈ near G S u := by
  have h1 : j ∈ row G S B v \ row G S B u := by rw [hj]; simp
  obtain ⟨h2,h3⟩ := mem_sdiff.mp h1
  refine ⟨h2,fun hu' => h3 (mem_row.mpr ⟨hu',(mem_row.mp h2).2⟩),?_⟩
  intro i hi hne' hn
  by_cases hb : i ∈ B
  · exact h.near_clique hu hb hne'.symm
  by_contra h0
  have h1 : i ∈ row G S B v \ row G S B u :=
    mem_sdiff.mpr ⟨mem_row.mpr ⟨hi,hb⟩,fun h => h0 (mem_row.mp h).1⟩
  rw [hj,mem_singleton] at h1
  exact hn h1

theorem third {j : V} (he : EvenDegrees G) (ht : Triple B (row G S B) u w v j) :
    Third G ((S.erase u).erase w) v j d := by
  obtain ⟨hu,hw,hv,huw,huv,hwv,ha,hb⟩ := ht
  obtain ⟨hj,ha',ha''⟩ := h.leave hu hv huv ha
  obtain ⟨_,hb',hb''⟩ := h.leave hw hv hwv hb
  obtain ⟨hjm,hjn⟩ := mem_row.mp hj
  have hju : j ≠ u := by rintro rfl; exact hjn hu
  have hjw : j ≠ w := by rintro rfl; exact hjn hw
  have hvu := h.near_clique hu hv huv
  have hwu := h.near_clique hu hw huw
  have hvw : v ∈ near G (S.erase u) w := by
    rw [near_erase hwu]
    exact mem_erase.mpr ⟨huv.symm,h.near_clique hw hv hwv⟩
  have hs : near G ((S.erase u).erase w) v = ((near G S v).erase u).erase w := by
    rw [near_erase hvw,near_erase hvu]
  refine ⟨mem_erase.mpr ⟨hwv.symm,mem_erase.mpr ⟨huv.symm,h.sub hv⟩⟩,
    h.deg_eq hv,?_,?_,?_,(h.row_deg he hv hj).2.1,?_⟩
  · have hl := (h.row_deg he hv hj).2.2
    rw [size_drop hvw,size_drop hvu,(h.peak _ hv).2]
    omega
  · rw [hs]
    exact mem_erase.mpr ⟨hjw,mem_erase.mpr ⟨hju,hjm⟩⟩
  · have h0 : j ∉ near G (S.erase u) w := by rw [near_erase hwu]; simp [hb']
    exact (size_same hjw h0).trans ((size_same hju ha').trans (h.outside _ hv _ hj).1)
  · intro i hi
    rw [hs] at hi
    obtain ⟨hij,hi'⟩ := mem_erase.mp hi
    obtain ⟨hiw,hi'⟩ := mem_erase.mp hi'
    obtain ⟨hiu,hi'⟩ := mem_erase.mp hi'
    have h1 := ha'' i hi' hiu hij
    have h2 : i ∈ near G (S.erase u) w := by
      rw [near_erase hwu]
      exact mem_erase.mpr ⟨hiu,hb'' i hi' hiw hij⟩
    obtain ⟨hf,hc⟩ := h.clean hv _ hi'
    have hl := nontrivial_deg he h1
    refine ⟨hc.trans_eq (h.deg_eq hv),?_⟩
    unfold Full at hf
    rw [size_drop h2,size_drop h1,hf]
    omega

end Block

end Schrijver.Loop

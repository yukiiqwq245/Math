import Schrijver.Cliques

/-! # A nonempty row and the benefit from its smaller degrees -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B : Finset V} {d : ℕ}

namespace Block

theorem clean (h : Block G S B d) (hv : v ∈ B) : Clean G S v := by
  intro i hi
  rw [h.deg_eq hv]
  by_cases hb : i ∈ B
  · exact ⟨h.full _ hb,(h.deg_eq hb).le⟩
  have hm := h.outside _ hv i (mem_row.mpr ⟨hi,hb⟩)
  exact ⟨hm.1,hm.2.le⟩

theorem row_ne (h : Block G S B d) (hc : G.Preconnected) (hn : ¬CliqueComponents G)
    (hv : v ∈ B) : (row G S B v).Nonempty := by
  by_contra h0
  have h1 : ClosedPart G (fun i => i ∈ B) := by
    intro i j e hi
    by_contra hj
    exact h0 (card_pos.mp ((card_pos.mpr (show (row G S B i).Nonempty from
      ⟨j,mem_row.mpr ⟨adj_near (h.full _ hi) e,hj⟩⟩)).trans_eq (h.same_size hi hv)))
  have ha (i : V) := propagate (v:=v) hc h1 hv i
  exact hn (fun i j _ => h.clique i (ha i) j (ha j))

theorem even (h : Block G S B d) (he : EvenDegrees G) : Even d := by
  obtain ⟨v,hv⟩ := h.members
  rw [← h.deg_eq hv]
  exact he v

theorem row_deg (h : Block G S B d) (he : EvenDegrees G) (hv : v ∈ B)
    (hi : i ∈ row G S B v) :
    2 ≤ deg G i ∧ deg G i ≤ d-2 ∧ 4 ≤ d := by
  have h1 := nontrivial_deg he (mem_row.mp hi).1
  have h2 := (h.outside _ hv i hi).2
  obtain ⟨m,hm⟩ := h.even he
  obtain ⟨n,hn⟩ := he i
  omega

theorem row_gain (h : Block G S B d) (he : EvenDegrees G) (hp : Above G p)
    (hv : v ∈ B) :
    -alpha d + (row G S B v).card * gap d ≤ gain G p S v := by
  have h1 := full_subset he hp (h.sub hv) (h.full _ hv) (N:=row G S B v)
    sdiff_subset (fun i hi _ => h.clean hv i hi)
  have h2 := all_full_cost he (h.full _ hv) (fun i hi => (h.clean hv i hi).1)
  rw [h.deg_eq hv] at h1 h2
  have h3 : (row G S B v).card * gap d ≤ ∑ i ∈ row G S B v, (coeff G S i - beta d) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨ha,hb,hd⟩ := h.row_deg he hv hi
    rw [coeff_full (h.outside _ hv i hi).1,gap]
    exact sub_le_sub (beta_mono ha hb (he _) (prev_even hd (h.even he)).2) le_rfl
  linarith only [h1,h2,h3]

end Block

end Schrijver.Loop

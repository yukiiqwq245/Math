import Schrijver.HybridCutoff

/-! # A degree-dependent threshold for true twins in any graph -/
noncomputable section
namespace Schrijver
open Real Finset
open scoped Classical

open Scalar Loop
variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem Loop.dense_general {p : ℕ → ℝ} {S : Finset V}
    (he : EvenDegrees G) (hp : Above G p) (hx : ExactSmall p) (hc : G.Preconnected)
    (hnc : ¬CliqueComponents G) (hs : S.Nonempty) (hn : ¬Descends G p S) :
    ∃ B W d, DenseBlock G S B W d := by
  obtain ⟨B,d,hb,h⟩ := max_residual he hp hc hnc hs hn
  obtain ⟨W,hw⟩ := h.twins he hp
  have hd := h.small_cutoff he hp hx
  have hf : 3*deficit G W d ≤ 2*d :=
    le_of_not_gt (fun hx => hn (hw.deficit_move he hp hd h.dense hx))
  have hk : 3*W.card ≤ d := by have := hw.double_le he; omega
  exact ⟨B,W,d,hw,hd,hb,hk,hf,fun _ hi =>
    le_of_not_gt fun hx => hn (hw.outer_move he hp hd hb hk hi hx)⟩


/-- A set of true twins of degree d. -/
def TrueTwins (G : SimpleGraph V) (C : Finset V) (d : ℕ) :=
  (∀ i ∈ C, deg G i = d) ∧ ∀ i ∈ C, ∀ j ∈ C, ∀ z : V,
    (i = z ∨ G.Adj i z) ↔ (j = z ∨ G.Adj j z)

def SmallTwinClasses (G : SimpleGraph V) :=
  ∀ d, 20 ≤ d → ∀ C : Finset V, TrueTwins G C d → 3*C.card ≤ 2*d+2

theorem Loop.TwinSet.true_twins {S B W : Finset V} {d : ℕ} (h : TwinSet G S B W d) :
    TrueTwins G B d := by
  refine ⟨fun _ hi => h.toBlock.deg_eq hi,fun i hi j hj z => ?_⟩
  have hm : z ∈ insert i (nbr G i) ↔ z ∈ insert j (nbr G j) := by
    rw [h.closed_neighbourhood hi,h.closed_neighbourhood hj]
  simpa only [mem_insert,mem_nbr,eq_comm] using hm

theorem TrueTwins.lift {s : V → Prop} [DecidablePred s] (hs : ClosedPart G s)
    {d : ℕ} {C : Finset {x // s x}} (hc : TrueTwins (part G s) C d) :
    TrueTwins G (C.image Subtype.val) d := by
  constructor
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [← hs.deg_part x]
    exact hc.1 x hx
  · intro i hi j hj z
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    by_cases hz : s z
    · have hh := hc.2 x hx y hy ⟨z,hz⟩
      simp only [Subtype.ext_iff] at hh
      exact hh
    · have h (u : {x // s x}) : ¬(u.val = z ∨ G.Adj u.val z) :=
        fun hu => hz (hu.elim (fun e => e ▸ u.property) (fun e => hs e u.property))
      exact iff_of_false (h x) (h y)

theorem SmallTwinClasses.part {s : V → Prop} [DecidablePred s] (h : SmallTwinClasses G)
    (hs : ClosedPart G s) : SmallTwinClasses (part G s) := by
  intro d hd C hc
  have hh := h d hd _ (hc.lift hs)
  rwa [card_image_of_injective _ Subtype.val_injective] at hh

theorem small_twins_slack (he : EvenDegrees G) (hc : G.Preconnected)
    (hn : ¬CliqueComponents G) (hs : SmallTwinClasses G) {p : ℕ → ℝ} (hp : Above G p)
    (hx : ExactSmall p) : 0 < slack G p univ := by
  apply strict_descent he hn
  intro S hS
  by_contra hu
  obtain ⟨B,W,d,hb⟩ := dense_general he hp hx hc hn hS hu
  exact (hs _ hb.large _ hb.true_twins).not_gt hb.core_size

end Schrijver

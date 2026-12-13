import Schrijver.Residual

/-! # A sufficient clique condition, including all even graphs of maximum degree four -/
noncomputable section
namespace Schrijver
open Real Finset
open scoped Classical

open Scalar Loop
variable {V : Type} [Fintype V] {G : SimpleGraph V}

def DegreeClique (G : SimpleGraph V) (C : Finset V) (d : ℕ) :=
  (∀ i ∈ C, deg G i = d) ∧ (∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)

def SparseAtMaxima (G : SimpleGraph V) :=
  ∀ d, 6 ≤ d → ∀ C : Finset V, DegreeClique G C d → 3*C.card ≤ d+3

theorem DegreeClique.lift {s : V → Prop} [DecidablePred s] (hs : ClosedPart G s)
    {d : ℕ} {C : Finset {x // s x}} (hc : DegreeClique (part G s) C d) :
    DegreeClique G (C.image Subtype.val) d := by
  constructor
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [← hs.deg_part x]
    exact hc.1 x hx
  · intro i hi j hj hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact hc.2 x hx y hy (fun eq => hn (congrArg Subtype.val eq))

theorem SparseAtMaxima.part {s : V → Prop} [DecidablePred s] (h : SparseAtMaxima G)
    (hs : ClosedPart G s) : SparseAtMaxima (part G s) := by
  intro d hd C hc
  have hh := h d hd _ (hc.lift hs)
  rwa [card_image_of_injective _ Subtype.val_injective] at hh

theorem sparse_slack (he : EvenDegrees G) (hc : G.Preconnected)
    (hn : ¬CliqueComponents G) (hs : SparseAtMaxima G) {p : ℕ → ℝ} (hp : Above G p) :
    0 < slack G p univ := by
  apply residual_strict he hp hc hn
  intro S B d h
  exact h.dense.not_ge (hs d h.pos B ⟨fun _ hi => h.toBlock.deg_eq hi,h.clique⟩)

/-- An explicit graph inequality in all even degrees. -/
theorem sparse_upper (he : EvenDegrees G) (hc : G.Preconnected) (ht : G ≠ ⊤)
    (hs : SparseAtMaxima G) :
    log (epsilon G) < ∑ i, ((↑(deg G i/2:ℕ):ℝ)*log 2+bar (deg G i)) :=
  proxy_bound he (sparse_slack he hc (mt (clique_iff_top hc).mp ht) hs (proxy_above G))

theorem sharp_sparse (he : EvenDegrees G) (hs : SparseAtMaxima G)
    (hl : ∀ i, Enough (deg G i)) : Sharp G := by
  refine by_components (fun _ _ H => SparseAtMaxima H ∧ ∀ i, Enough (deg H i))
    ?_ ?_ he ⟨hs,hl⟩
  · intro W _ H s _ h hH
    refine ⟨hH.1.part h,fun i => ?_⟩
    rw [h.deg_part]
    exact hH.2 _
  · intro W _ H hc hh hH
    by_cases hn : CliqueComponents H
    · exact sharp_of_cliques hh hn
    exact sharp_of_strict hh hn (sparse_slack hh hc hn hH.1
      (fun i => price_above (hh i) (hH.2 i)))

theorem sharp_sparse_low (he : EvenDegrees G) (hs : SparseAtMaxima G)
    (hl : ∀ i, deg G i ≤ 12) : Sharp G := sharp_sparse he hs fun i => enough_low (hl i)

/-- All finite even graphs of maximum degree at most four, with equality. -/
theorem sharp_degree_four (he : EvenDegrees G) (hd : ∀ i, deg G i ≤ 4) : Sharp G := by
  refine sharp_sparse_low he ?_ (fun i => (hd i).trans (by decide))
  intro d hh C hc
  by_cases hn : C.Nonempty
  · obtain ⟨i,hi⟩ := hn
    have h1 := hc.1 i hi
    have h2 := hd i
    omega
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    omega

end Schrijver

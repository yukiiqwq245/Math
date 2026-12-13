import Schrijver.EdgePolynomial
import Schrijver.ActiveNetwork

/-! # Writing each term of the edge expansion as a product over vertices -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

variable {A V : Type} {E D : Finset A} {p : A → A} {a : A}

variable [Fintype V]

theorem fibre_prod (r : A → V) (E : Finset A) (f : V → ℝ) :
    ∏ a ∈ E, f (r a) = ∏ i, f i ^ occ r E i := by
  rw [← prod_fiberwise_of_maps_to (s:=E) (t:=univ) (g:=r) (fun _ _ => mem_univ _)]
  refine prod_congr rfl fun i _ => ?_
  rw [occ,atRow,← prod_const]
  exact prod_congr rfl fun a ha => congrArg f (mem_filter.mp ha).2

omit [Fintype V] in
theorem fibre_diff (r : A → V) (hd : D ⊆ E) (i : V) :
    occ r (E \ D) i = occ r E i - occ r D i := by
  have hh : atRow r (E \ D) i = atRow r E i \ atRow r D i := by
    ext a; simp; tauto
  rw [occ,hh,card_sdiff_of_subset (show atRow r D i ⊆ atRow r E i from filter_subset_filter _ hd)]
  rfl

theorem entry_prod (r : A → V) (hd : D ⊆ E) (f g : V → ℝ) :
    ∏ b ∈ E, entry (f ∘ r) (g ∘ r) D b =
      ∏ i, g i ^ (occ r E i-occ r D i) * f i ^ occ r D i := by
  rw [← prod_sdiff (f:=entry (f ∘ r) (g ∘ r) D) hd]
  have h1 : ∏ b ∈ E \ D, entry (f ∘ r) (g ∘ r) D b = ∏ b ∈ E \ D, g (r b) :=
    prod_congr rfl fun b hb => if_neg (mem_sdiff.mp hb).2
  have h2 : ∏ b ∈ D, entry (f ∘ r) (g ∘ r) D b = ∏ b ∈ D, f (r b) :=
    prod_congr rfl fun b hb => if_pos hb
  rw [h1,h2,fibre_prod,fibre_prod,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [fibre_diff r hd]

end Schrijver.Circular

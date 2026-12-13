import Schrijver.GroupTerms

/-! # The cosine polynomial of a graph -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}

def high (a : V × V) : Prop := Fintype.equivFin V a.1 < Fintype.equivFin V a.2
def branch (x : V → ℝ) (a : V × V) := if high a then cos (x a.1 - x a.2) else 1
def kernel (G : SimpleGraph V) (x : V → ℝ) :=
  ∏ a ∈ inside G univ, branch x a

def monomial (G : SimpleGraph V) (D : Finset (V × V)) (x : V → ℝ) :=
  ∏ i, cos (x i) ^ (deg G i - occ Prod.fst D i) * sin (x i) ^ occ Prod.fst D i

theorem branch_pair (h : i ≠ j) (x : V → ℝ) :
    branch x (i,j) * branch x (j,i) = cos (x i-x j) := by
  rcases lt_or_gt_of_ne (fun hh => h ((Fintype.equivFin V).injective hh)) with hl|hl
  · simp [branch,high,hl,hl.not_gt]
  · simp [branch,high,hl,hl.not_gt]
    rw [← neg_sub,cos_neg]

theorem at_univ (G : SimpleGraph V) (i : V) :
    occ Prod.fst (inside G univ) i = deg G i := by
  rw [inside,occ_bits,near_univ]
  rfl

theorem kernel_poly (G : SimpleGraph V) (x : V → ℝ) :
    kernel G x = ∑ D ∈ classes (inside G univ) (swapInside G univ), monomial G D x := by
  have hh := by_swap G univ
  have hp : Paired (swapInside G univ) (inside G univ) :=
    ⟨hh.inv,hh.stable,fun a => (hh.move a).mpr⟩
  have ht (a) (ha : a ∈ inside G univ) :
      branch x a * branch x (swapInside G univ a) =
        ((sin ∘ x) ∘ Prod.fst) a * ((sin ∘ x) ∘ Prod.fst) (swapInside G univ a) +
        ((cos ∘ x) ∘ Prod.fst) a * ((cos ∘ x) ∘ Prod.fst) (swapInside G univ a) := by
    obtain ⟨i,j⟩ := a
    have hj := mem_inside.mp ha
    rw [swap_inside hj,branch_pair (mem_near.mp hj).2.2.ne,cos_sub,add_comm]
    rfl
  rw [kernel,edge_polynomial hp _ _ _ ht]
  apply sum_congr rfl
  intro D hd
  rw [entry_prod _ (mem_classes.mp hd).1]
  simp only [at_univ,Function.comp_apply,monomial]

theorem kernel_continuous (G : SimpleGraph V) : Continuous (kernel G) := by
  unfold kernel
  refine continuous_finsetProd _ fun a _ => ?_
  simp only [branch]
  split <;> fun_prop

end Schrijver.Circular

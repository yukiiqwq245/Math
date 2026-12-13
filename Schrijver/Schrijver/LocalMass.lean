import Schrijver.SignPair

/-! # Cosine products on subsets and their Gaussian center -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


def arc (G : SimpleGraph V) (x : V → ℝ) (i j : V) :=
  if G.Adj i j then cos (x i - x j) else 1

def form (G : SimpleGraph V) (S : Finset V) (x : V → ℝ) :=
  ∏ a ∈ web S, arc G x a.1 a.2

def localMass (G : SimpleGraph V) (c : ℝ) (S : Finset V) (x : V → ℝ) :=
  if short S x then exp (-c * (∑ i ∈ S, x i)^2) * form G S x else 0

omit [Fintype V] in
theorem arc_comm (G : SimpleGraph V) (x : V → ℝ) (i j : V) : arc G x i j = arc G x j i := by
  unfold arc
  rw [G.adj_comm,← neg_sub,cos_neg]

theorem form_insert (G : SimpleGraph V) (x : V → ℝ) (hi : i ∉ S) :
    form G (insert i S) x = (∏ j ∈ S, arc G x i j) * form G S x :=
  prod_web_insert hi _ (arc_comm G x)

theorem complete_form (S : Finset V) (x : V → ℝ) :
    form ⊤ S x = ∏ a ∈ web S, cos (x a.1 - x a.2) :=
  prod_congr rfl (fun _ ha => if_pos (show _ from (mem_web ha).2.2))

theorem form_kernel (G : SimpleGraph V) (x : V → ℝ) : form G univ x = kernel G x := by
  unfold form arc kernel branch
  rw [← prod_filter,← prod_filter]
  refine prod_congr ?_ fun _ _ => rfl
  ext ⟨i,j⟩
  simp only [web,mem_filter,mem_inside,mem_near,mem_product,mem_univ,true_and,and_comm]

theorem form_positive (G : SimpleGraph V) (hs : short S x) : 0 < form G S x := by
  apply prod_pos
  intro a ha
  unfold arc
  split
  · exact short_cos hs (mem_web ha).1 (mem_web ha).2.1
  · exact one_pos

theorem form_bound (G : SimpleGraph V) (S : Finset V) (x : V → ℝ) : |form G S x| ≤ 1 := by
  rw [form,abs_prod]
  refine prod_le_one (fun _ _ => abs_nonneg _) ?_
  intro a _
  unfold arc
  split
  · exact abs_cos_le_one _
  · simp

theorem mass_nonneg (G : SimpleGraph V) (c : ℝ) (S : Finset V) (x : V → ℝ) :
    0 ≤ localMass G c S x := by
  unfold localMass
  split
  · exact (mul_pos (exp_pos _) (form_positive G ‹_›)).le
  · exact le_rfl

end Schrijver.Circular

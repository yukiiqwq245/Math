import Schrijver.StripIntegral

/-! # A sharp one-edge comparison for every pinned short integral -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


open Marginal
variable {k o : V} {a b t r : ℝ}


def fill (G : SimpleGraph V) (i j : V) := G ⊔ SimpleGraph.edge i j

omit [Fintype V] in
theorem fill_adj {u w : V} (hji : j ≠ i) : (fill G i j).Adj u w ↔
    G.Adj u w ∨ u = i ∧ w = j ∨ u = j ∧ w = i := by
  rw [fill,SimpleGraph.sup_adj,SimpleGraph.edge_adj]
  grind

omit [Fintype V] in
theorem fill_comm (G : SimpleGraph V) (i j : V) : fill G i j = fill G j i := by
  ext u w; simp only [fill,SimpleGraph.sup_adj,SimpleGraph.edge_adj]
  tauto

theorem fill_form (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) (h : ¬G.Adj i j) (x : V → ℝ) :
    form (fill G i j) S x = form G S x * cos (x i-x j) := by
  let A := S.erase i
  have hn : i ∉ A := notMem_erase _ _
  have hm : j ∈ A := mem_erase.mpr ⟨hji,hj⟩
  have h1 : form (fill G i j) A x = form G A x := by
    refine prod_congr rfl fun p hp => ?_
    obtain ⟨ha,hb,_⟩ := mem_web hp
    simp [arc,fill_adj hji,(mem_erase.mp ha).1,(mem_erase.mp hb).1]
  have h2 : (∏ k ∈ A, arc (fill G i j) x i k) =
      (∏ k ∈ A, arc G x i k) * cos (x i-x j) := by
    have he : ∏ k ∈ A.erase j, arc (fill G i j) x i k = ∏ k ∈ A.erase j, arc G x i k := by
      refine prod_congr rfl fun k hk => ?_
      simp [arc,fill_adj hji,hji.symm,(mem_erase.mp hk).1]
    rw [← prod_erase_mul _ _ hm,← prod_erase_mul A (fun k => arc G x i k) hm,he]
    simp [arc,fill_adj hji,h]
  have he : insert i A = S := insert_erase hi
  rw [← he,form_insert _ _ hn,form_insert _ _ hn,h1,h2,mul_right_comm]

theorem fill_strip (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) (hjo : j ≠ o)
    (h : ¬G.Adj i j) (t : ℝ) :
    marginal (stripMass (fill G i j) S o i j) t = marginal (stripMass G S o i j) t * cos t := by
  rw [marginal,marginal,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [strip_eq,strip_eq,fill_form hi hj hji h,place_gap hji hjo]
  split <;> simp

theorem fill_integral (hr : 0 < r) (ho : o ∈ S) (hi : i ∈ S) (hj : j ∈ S)
    (hio : i ≠ o) (hji : j ≠ i) (hjo : j ≠ o) (h : ¬G.Adj i j) (hc : Controls G S i j r) :
    exp (-r/2) * J G S o ≤ J (fill G i j) S o := by
  have hf := adjusted_family hr hi hj hji hjo hc
  rw [strip_formula G ho hi hj hio hji hjo,strip_formula _ ho hi hj hio hji hjo]
  simp_rw [fill_strip hi hj hji hjo h]
  refine cosine_compare hr hf.marginal_concave (marginal_even hf (adjusted_even _ _ _ _ _ _))
    (fun _ => integral_nonneg (hf.nn _)) (strip_int G S o i j).integral_prod_left
    (strip_normal G S o i j r) ?_
  simp_rw [← fill_strip hi hj hji hjo h]
  exact (strip_int _ _ _ _ _).integral_prod_left

end Schrijver.Circular

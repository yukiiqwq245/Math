import Schrijver.Fourier

/-! # Sums and products with one entry for each unordered pair -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


def web (S : Finset V) := (S ×ˢ S).filter high

theorem mem_web {a : V × V} (ha : a ∈ web S) :
    a.1 ∈ S ∧ a.2 ∈ S ∧ a.1 ≠ a.2 := by
  obtain ⟨hh,ht⟩ := mem_filter.mp ha
  exact ⟨(mem_product.mp hh).1,(mem_product.mp hh).2,
    fun h => (show Fintype.equivFin V a.1 ≠ Fintype.equivFin V a.2 from ne_of_lt ht)
      (congrArg _ h)⟩

@[to_additive]
theorem prod_web_insert {M : Type} [CommMonoid M] (hi : i ∉ S) (f : V → V → M)
    (hs : ∀ a b, f a b = f b a) :
    (∏ a ∈ web (insert i S), f a.1 a.2) = (∏ j ∈ S, f i j) * ∏ a ∈ web S, f a.1 a.2 := by
  simp only [web,prod_filter,prod_product,prod_insert hi,high,lt_self_iff_false,if_false,
    one_mul,prod_mul_distrib,← mul_assoc]
  congr 1
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have he : Fintype.equivFin V i ≠ Fintype.equivFin V j :=
    fun h => hi (((Fintype.equivFin V).injective h).symm ▸ hj)
  rcases lt_or_gt_of_ne he with h|h
  · simp [h,h.not_gt]
  · simp [h,h.not_gt,hs j i]

theorem web_count (S : Finset V) :
    ((web S).card:ℝ) = S.card * ((S.card:ℝ)-1)/2 := by
  induction S using Finset.induction_on with
  | empty => simp [web]
  | @insert i S hi ih =>
    have hh := sum_web_insert hi (fun _ _ => (1:ℝ)) (fun _ _ => rfl)
    simp only [sum_const,nsmul_eq_mul,mul_one] at hh
    rw [hh,ih,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    ring

theorem web_ends (f : V → ℝ) (S : Finset V) :
    (∑ a ∈ web S, (f a.1 + f a.2)) = ((S.card:ℝ)-1) * ∑ i ∈ S, f i := by
  induction S using Finset.induction_on with
  | empty => simp [web]
  | @insert i S hi ih =>
    rw [sum_web_insert hi (fun i j => f i + f j) (fun i j => add_comm _ _),ih,
      card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,sum_add_distrib,sum_const,
      nsmul_eq_mul,sum_insert hi]
    ring

theorem web_sq (x : V → ℝ) (S : Finset V) :
    (∑ i ∈ S, x i)^2 = (∑ i ∈ S, (x i)^2) + ∑ a ∈ web S, 2*x a.1*x a.2 := by
  induction S using Finset.induction_on with
  | empty => simp [web]
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,add_sq,ih,
      sum_web_insert hi (fun i j => 2*x i*x j) (fun i j => by ring),← mul_sum]
    ring

end Schrijver.Circular

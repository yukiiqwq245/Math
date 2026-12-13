import Schrijver.Targets

/-! # The two-row Cauchy step for a crossing pair -/
noncomputable section
namespace Schrijver.Closure
open Real Finset Port Network Cutset
open scoped Classical

variable {V A : Type} [Fintype V] {g : A → V} {H T K D : Finset A}
  {p : A → A} {b : V → ℕ} {i j : V} {a : A}
open Network


variable {E : Finset A} {f : V → Finset A → ℝ}

theorem two_bits (x y z w : ℝ) :
    x*z + y*w ≤ √(x^2+y^2)*√(z^2+w^2) := by
  rw [← sqrt_mul (by positivity)]
  apply le_sqrt_of_sq_le
  nlinarith [sq_nonneg (x*w-y*z)]

theorem two_rows (h : i ≠ j) (x y z : V → ℝ) (hn : ∀ u, 0 ≤ x u)
    (he : ∀ u, u ≠ i → u ≠ j → x u = y u ∧ x u = z u)
    (hi : z i = √(x i^2+y i^2)) (hj : z j = √(x j^2+y j^2)) :
    (∏ u, x u) + ∏ u, y u ≤ ∏ u, z u := by
  let T := (univ.erase i).erase j
  have h2 : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  have hh (u) (hu : u ∈ T) := he u (mem_erase.mp (mem_erase.mp hu).2).1 (mem_erase.mp hu).1
  have h1 : ∏ u ∈ T, y u = ∏ u ∈ T, x u := prod_congr rfl fun u hu => (hh u hu).1.symm
  have h3 : ∏ u ∈ T, z u = ∏ u ∈ T, x u := prod_congr rfl fun u hu => (hh u hu).2.symm
  have ht (r : V → ℝ) : ∏ u, r u = r i*r j*∏ u ∈ T, r u := by
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _ h2,mul_assoc]
  rw [ht x,ht y,ht z,h1,h3,hi,hj,← add_mul]
  exact mul_le_mul_of_nonneg_right (two_bits _ _ _ _) (prod_nonneg (fun u _ => hn u))

def shrink (g : A → V) (p : A → A) (a : A) (f : V → Finset A → ℝ) (i : V) (X : Finset A) :=
  if i = g a ∨ i = g (p a) then
    √(f i X ^2 + f i (X ∪ atRow g (pair p a) i) ^2) else f i X

omit [Fintype V] in
theorem at_union (g : A → V) (E D : Finset A) (i : V) :
    atRow g (E ∪ D) i = atRow g E i ∪ atRow g D i := filter_union _ _ _

theorem step_le (ha : g a ≠ g (p a)) (hn : ∀ i X, 0 ≤ f i X) (D : Finset A) :
    (∏ i, f i (atRow g D i)) + ∏ i, f i (atRow g (D ∪ pair p a) i) ≤
      ∏ i, shrink g p a f i (atRow g D i) := by
  apply two_rows ha _ _ _ (fun i => hn _ _)
  · intro i hi hj
    have he : atRow g (pair p a) i = ∅ := by
      simp [atRow,pair,filter_insert,hi.symm,hj.symm]
    simp [shrink,hi,hj,at_union,he]
  · simp [shrink,at_union]
  · simp [shrink,at_union]

end Schrijver.Closure

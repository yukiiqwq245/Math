import Schrijver.RowShift

/-! # A weighted double count with marked elements -/
noncomputable section
namespace Schrijver.Rows
open Real Finset
open scoped Classical

theorem marked_sum_le {α β : Type} (D E : Finset α) (p : α → Finset β)
    (q : α → Finset β) (f : α → ℝ) (g : α → ℝ)
    (u : α → β → α) (v : α → β → α)
    (hf : ∀ A ∈ D, ∀ x ∈ p A, u A x ∈ E ∧ x ∈ q (u A x))
    (hg : ∀ B ∈ E, ∀ y ∈ q B, v B y ∈ D ∧ y ∈ p (v B y))
    (hl : ∀ A ∈ D, ∀ x ∈ p A, v (u A x) x = A)
    (hr : ∀ B ∈ E, ∀ y ∈ q B, u (v B y) y = B)
    (h : ∀ A ∈ D, ∀ x ∈ p A, f A ≤ g (u A x)) :
    (∑ A ∈ D, (p A).card * f A) ≤ ∑ B ∈ E, (q B).card * g B := by
  have he : (∑ A ∈ D, ∑ x ∈ p A, g (u A x)) = ∑ B ∈ E, ∑ _ ∈ q B, g B := by
    rw [sum_sigma',sum_sigma']
    refine sum_nbij' (fun t => ⟨u t.1 t.2,t.2⟩) (fun t => ⟨v t.1 t.2,t.2⟩)
      (fun _ ht => mem_sigma.mpr (hf _ (mem_sigma.mp ht).1 _ (mem_sigma.mp ht).2))
      (fun _ ht => mem_sigma.mpr (hg _ (mem_sigma.mp ht).1 _ (mem_sigma.mp ht).2))
      ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨A,x⟩ ht
      obtain ⟨ha,hx⟩ := mem_sigma.mp ht
      simp only [hl A ha x hx]
    · rintro ⟨B,y⟩ ht
      obtain ⟨hb,hy⟩ := mem_sigma.mp ht
      simp only [hr B hb y hy]
  have hb : (∑ A ∈ D, ∑ _ ∈ p A, f A) ≤ ∑ A ∈ D, ∑ x ∈ p A, g (u A x) :=
    sum_le_sum (fun A ha => sum_le_sum (h A ha))
  simpa only [sum_const,nsmul_eq_mul] using hb.trans_eq he

end Schrijver.Rows

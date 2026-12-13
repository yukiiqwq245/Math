import Schrijver.LoopModel
import Schrijver.Mu

/-! # Positive expansion of the orientation partition sum -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {X : Row V}

def weight (G : SimpleGraph V) (X : Row V) := ∏ i, mu (deg G i) (X i).card

theorem weight_nn (G : SimpleGraph V) (X : Row V) : 0 ≤ weight G X :=
  prod_nonneg fun _ _ => mu_nn _ _

theorem used_card (he : EvenDegrees G) (h : ∀ i, X i ⊆ nbr G i) :
    ((used G X).card:ℝ) = (systems G).card * weight G X := by
  rw [used,systems,Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_prod,Nat.cast_prod,
    weight,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => keep_mu (he i) (h i)

theorem used_filter (G : SimpleGraph V) (X : Row V) :
    (systems G).filter (accepts X) = used G X := by
  ext; simp only [mem_used,mem_filter]

theorem ways_weighted (G : SimpleGraph V) (S : Finset V) (f : Sys V → ℝ) :
    ∑ m ∈ systems G, ways G S m*f m =
      ∑ X ∈ codes G S, ∑ m ∈ used G X, f m := by
  have hh (m : Sys V) : ways G S m*f m =
      ∑ X ∈ codes G S, if accepts X m then f m else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  simp_rw [hh]
  rw [sum_comm]
  exact sum_congr rfl fun X _ => by rw [← sum_filter,used_filter]

theorem weights (he : EvenDegrees G) (S : Finset V) :
    total G S = (systems G).card * ∑ X ∈ codes G S, weight G X := by
  have hh := ways_weighted G S (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at hh
  rw [total,hh,mul_sum]
  exact sum_congr rfl fun X h => used_card he (mem_codes.mp h).sub_nbr

theorem expansion (he : EvenDegrees G) (S : Finset V) :
    F G S = ∑ X ∈ codes G S, weight G X := by
  have hp : 0 < ((systems G).card : ℝ) := by exact_mod_cast systems_pos he
  rw [F,weights he S,mul_div_cancel_left₀ _ hp.ne']

theorem F_ge (he : EvenDegrees G) (S : Finset V) : 1 ≤ F G S := by
  have h : (fun _ : V => (∅ : Finset V)) ∈ codes G S :=
    mem_codes.mpr ⟨fun _ => empty_subset _,fun _ _ => by simp⟩
  rw [expansion he]
  refine le_trans ?_ (single_le_sum (f:=weight G) (fun _ _ => weight_nn _ _) h)
  have hz (i : V) : mu (deg G i) (∅ : Finset V).card = 1 := mu_zero (he i)
  simp only [weight,hz,prod_const_one,le_refl]

theorem F_empty (he : EvenDegrees G) : F G ∅ = 1 := by
  let X := fun _ : V => (∅ : Finset V)
  have hx : codes G ∅ = {X} := by
    ext Y
    rw [mem_codes,mem_singleton]
    constructor
    · intro h
      funext i
      exact subset_empty.mp (by simpa [near] using h.sub i)
    · rintro rfl
      exact ⟨fun _ => empty_subset _,fun _ _ => by simp [X]⟩
  rw [expansion he,hx,sum_singleton,weight]
  exact prod_eq_one fun i _ => mu_zero (he i)

end Schrijver.Loop

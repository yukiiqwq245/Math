import Schrijver.Possible

/-! # Exterior responses and a uniform bound on their fibres -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
  {X Y : Row V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
  {m : Sys V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}

def response (G : SimpleGraph V) (S : Finset V) (D : Finset (V × V)) :=
  ∑ X ∈ codes G S, weight G (fun i => X i ∪ rows D i)

theorem response_nn (G : SimpleGraph V) (S : Finset V) (D : Finset (V × V)) :
    0 ≤ response G S D := sum_nonneg fun _ _ => weight_nn _ _

theorem mass_eq (G : SimpleGraph V) (S : Finset V) (T : Finset (V × V)) (p) :
    Network.attachedMass G S T p = ∑ D ∈ classes T p, response G S D := by
  unfold Network.attachedMass response
  rw [sum_comm]
  exact sum_congr rfl fun D _ => sum_congr rfl fun X _ => Network.attached_weight G X D

def fibre (G : SimpleGraph V) (S : Finset V) (m : Sys V) (D : Finset (V × V)) :=
  (codes G S).filter fun X => Stable (localPair m) (bits X ∪ D)

theorem fibre_mem : X ∈ fibre G S m D ↔ Allowed G S X ∧ Stable (localPair m) (bits X ∪ D) :=
  by simp [fibre]

theorem fibre_le (hd : D ⊆ Subdivision.boundary G S) :
    ((fibre G S m D).card:ℝ) ≤ ways G S m := by
  rw [ways,Nat.cast_le]
  rcases (fibre G S m D).eq_empty_or_nonempty with h0 | ⟨X,hx⟩
  · rw [h0,card_empty]; exact Nat.zero_le _
  obtain ⟨hx,hp⟩ := fibre_mem.mp hx
  refine card_le_card_of_injOn (toggle X) ?_ (Function.Involutive.injective
    (show Function.Involutive (toggle X) from fun Y => toggle_twice X Y)).injOn
  intro Y hy
  obtain ⟨hy,hq⟩ := fibre_mem.mp hy
  refine mem_works.mpr ⟨hx.toggle hy,accepts_stable.mpr ?_⟩
  have ha : bits (toggle X Y) = symmDiff (bits Y ∪ D) (bits X ∪ D) := by
    rw [toggle_bits]
    ext i
    have h1 : i ∈ bits X → i ∉ D := fun h => disjoint_left.mp (apart hx hd) h
    have h2 : i ∈ bits Y → i ∉ D := fun h => disjoint_left.mp (apart hy hd) h
    simp only [mem_symmDiff,mem_union]
    tauto
  rw [ha]
  exact stable_symm hq hp

theorem response_eq (he : EvenDegrees G) (hd : D ⊆ Subdivision.boundary G S) :
    (systems G).card * response G S D =
      ∑ m ∈ systems G, ((fibre G S m D).card:ℝ) := by
  have hf (m) : ((fibre G S m D).card:ℝ) =
      ∑ X ∈ codes G S, if accepts (fun i => X i ∪ rows D i) m then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have ha (X : Row V) : bits (fun i => X i ∪ rows D i) = bits X ∪ D := by
      ext ⟨i,j⟩; simp
    congr 2
    ext X
    simp only [fibre_mem,mem_filter,mem_codes,accepts_stable,ha]
  simp_rw [hf]
  rw [response,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro X hx
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,used_filter,used_card he]
  rw [← bits_sub,bits_attached,← Transfer.flags_eq]
  exact sub_flags (mem_codes.mp hx) hd

end Schrijver.Cutset

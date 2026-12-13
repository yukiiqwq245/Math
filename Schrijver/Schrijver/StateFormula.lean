import Schrijver.StateCount

/-! # An exact counting identity for the active model -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {m : Sys V} {i j : V} {d : ℕ}

def norm (G : SimpleGraph V) (S : Finset V) := ∏ i ∈ S, (central (deg G i):ℝ)

theorem central_pos (d : ℕ) : 0 < central d := Nat.choose_pos (Nat.div_le_self _ _)

theorem norm_pos (G : SimpleGraph V) (S : Finset V) : 0 < norm G S :=
  prod_pos fun _ _ => by exact_mod_cast central_pos _

theorem norm_split (h : T ⊆ S) : norm G S = norm G (S \ T) * norm G T :=
  (prod_sdiff h).symm

theorem state_empty (G : SimpleGraph V) : (states G ∅).card = 1 := by
  rw [card_eq_one]
  refine ⟨fun _ => ∅,?_⟩
  ext X
  rw [mem_states,mem_singleton]
  constructor
  · intro h
    exact funext fun i => h.off _ (by simp)
  · rintro rfl
    exact ⟨⟨fun _ => empty_subset _,by simp,fun _ _ => rfl⟩,by simp⟩

theorem active_scale (he : EvenDegrees G) :
    (2:ℝ)^((flags G).card/2) * (∏ i, scale (deg G i)) = norm G univ := by
  have h := active_identity he ∅
  have hz : edges G ∅ = 0 := by simp [edges,inside,bits]
  rw [hz,F_empty he,admissible_card,state_empty,locals_card he,sdiff_empty,
    pow_zero,one_mul,one_mul,one_mul,Nat.cast_prod] at h
  exact h.symm

theorem state_identity (he : EvenDegrees G) (S : Finset V) :
    (2:ℝ)^(edges G S) * (states G S).card = F G S * norm G S := by
  have h := active_identity he S
  rw [admissible_card,locals_card he,Nat.cast_mul,Nat.cast_prod,mul_assoc (F G S),
    active_scale he,norm_split (G:=G) (subset_univ S)] at h
  apply mul_right_cancel₀ (norm_pos G (univ \ S)).ne'
  change (2:ℝ)^(edges G S) * ((states G S).card * norm G (univ \ S)) =
    F G S * (norm G (univ \ S) * norm G S) at h
  linarith only [h]

theorem states_pos (he : EvenDegrees G) (S : Finset V) :
    0 < ((states G S).card:ℝ) := by
  have h := (state_identity he S).trans_gt (mul_pos (F_pos he _) (norm_pos _ _))
  exact pos_of_mul_pos_right h (by positivity)

end Schrijver.Loop

import Schrijver.Traffic

/-! # Conditioning on an invariant set can only decrease the first moment -/
noncomputable section
namespace Schrijver.Port
open Real Finset
open scoped Classical

def z (d q : ℕ) : ℝ := ((d:ℝ)-q)/(q*(d-1:ℝ))

theorem z_nn {d q : ℕ} (h : q ≤ d) (hq : 1 ≤ q) : 0 ≤ z d q := by
  have h1 : (q:ℝ) ≤ d := by exact_mod_cast h
  have h2 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  exact div_nonneg (by linarith) (mul_nonneg (by positivity) (by linarith))

theorem monotone_ratio {d a q : ℝ} (hq : 1 ≤ q) (ha : 1 < a) (hd : a ≤ d) :
    (a-q)/(a-1) ≤ (d-q)/(d-1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hd)]

variable {V : Type} [Fintype V] {S F A : Finset V}

theorem conditional (ha : A ⊆ S) (hf : F ⊆ S \ A) (hq : F.Nonempty) :
    ∑ p ∈ keep S A, traffic F p ≤ (keep S A).card * (F.card:ℝ)^2*z S.card F.card := by
  rcases (keep S A).eq_empty_or_nonempty with h|⟨p,hp⟩
  · simp [h]
  obtain ⟨hp,hs⟩ := mem_keep.mp hp
  have h1 := stable_even hp sdiff_subset (hp.stable.diff hs)
  have h2 : 1 ≤ F.card := card_pos.mpr hq
  have h3 := card_le_card hf
  have h4 : 2 ≤ (S \ A).card := by obtain ⟨m,hm⟩ := h1; omega
  have h5 : 1 ≤ (F.card:ℝ) := by exact_mod_cast h2
  have h6 : 1 < ((S \ A).card:ℝ) := by exact_mod_cast (by omega : 1 < (S \ A).card)
  have h7 : ((S \ A).card:ℝ) ≤ S.card := by exact_mod_cast card_le_card sdiff_subset
  have h8 : 0 < (F.card:ℝ) := by linarith
  have h9 : 0 < ((S \ A).card:ℝ)-1 := by linarith
  have h10 : 0 < (S.card:ℝ)-1 := by linarith
  calc
    _ = ((keep S A).card:ℝ)*F.card*((((S \ A).card:ℝ)-F.card)/(((S \ A).card:ℝ)-1)) := by
      rw [← mul_div_assoc,eq_div_iff h9.ne']
      linarith only [keep_traffic ha hf]
    _ ≤ ((keep S A).card:ℝ)*F.card*(((S.card:ℝ)-F.card)/((S.card:ℝ)-1)) :=
      mul_le_mul_of_nonneg_left (monotone_ratio h5 h6 h7) (by positivity)
    _ = _ := by unfold z; field_simp

end Schrijver.Port

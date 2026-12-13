import Schrijver.OpenStep

/-! # Rational inequalities behind (9) -/
noncomputable section
namespace Schrijver.Open

theorem upper_alg {D j : ℝ} (hj : 2 ≤ j) (hd : j ≤ D) :
    ratio D * arg D j - ratio D * nextArg D j ≤
      j*((1-ratio D)*(arg D j-arg D (j-1))) := by
  have hD : 0 < D := by linarith
  have hq : 0 < D+2-j := by linarith
  rw [arg_next hD, arg_eq, arg_eq, arg_eq,
    show D+2-(j-1) = (D+2-j)+1 by ring,
    show D+1+2-j = (D+2-j)+1 by ring, ratio]
  have h0 : 0 < j := by linarith
  have h1 : 0 < j-1 := by linarith
  field_simp
  rw [← sub_nonneg]
  obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hd
  obtain ⟨b,hb,rfl⟩ := le_iff_exists_nonneg_add.mp hj
  ring_nf
  positivity

theorem lower_alg {D j : ℝ} (hj : 2 ≤ j) (hd : j ≤ D) :
    j*((1-ratio D)*(nextArg D j-nextArg D (j-1))) ≤
      (arg D j-nextArg D j)*(1-ratio D * nextArg D (j-1)) := by
  have hD : 0 < D := by linarith
  have hq : 0 < D+2-j := by linarith
  have hl := (next_le (by linarith : 1 ≤ j) hd)
  have hu : ratio D * nextArg D (j-1) ≤ 1/(D+2-j+2) := by
    rw [arg_next hD]
    have hp : j-1 ≤ D+1 := by linarith
    have h2 : 1 ≤ j-1 := by linarith
    apply (scale_le h2 hp (Z_nn h2 hp)).trans
    simpa only [show D+1+2-(j-1) = D+2-j+2 by ring] using Z_bound h2 hp
  refine le_trans (b:=(arg D j-nextArg D j)*((D+2-j+1)/(D+2-j+2))) ?_ ?_
  · rw [arg_eq]
    unfold nextArg Z ratio
    rw [show D+1+2-j = D+2-j+1 by ring,show D+1+2-(j-1) = D+2-j+2 by ring]
    have h0 : 0 < j := by linarith
    have h1 : 0 < j-1 := by linarith
    field_simp
    rw [← sub_nonneg]
    obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hd
    obtain ⟨b,hb,rfl⟩ := le_iff_exists_nonneg_add.mp hj
    ring_nf
    positivity
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hl)
    have he : (D+2-j+1)/(D+2-j+2) = 1 - 1/(D+2-j+2) := by
      field_simp
      ring
    linarith

end Schrijver.Open

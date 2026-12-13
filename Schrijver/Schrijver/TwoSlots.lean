import Schrijver.Kernel
import Schrijver.Blend

/-! # The stronger bound for two free ends -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}
  {Y : Row V} {x : ℝ} {p : V → V}

omit [Fintype V] in
theorem two_values {F U : Finset V} (h : Pairs U p) (hf : F ⊆ U) (hc : F.card = 2) :
    traffic F p = 0 ∨ traffic F p = 2 := by
  by_cases he : ∀ a ∈ F, p a ∉ F
  · right
    have hh : freeOut F p = F := filter_true_of_mem he
    simp [traffic,hh,hc]
  · push Not at he
    obtain ⟨a,ha,hpa⟩ := he
    have hi := (h.move a).mpr (hf ha)
    have hh : F = {p a,a} := by
      symm
      apply eq_of_subset_of_card_le
      · intro j hj
        simp only [mem_insert,mem_singleton] at hj
        rcases hj with rfl|rfl <;> assumption
      rw [hc,card_pair hi]
    have h0 : freeOut F p = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hj,hn⟩ := mem_filter.mp hj
      rw [hh,mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · rw [h.inv] at hn
        exact hn ha
      · exact hn hpa
    left; simp [traffic,h0]

theorem amp_two (h : q G S v i = 2)
    (hp : Pairs (nbr G i) p) (hx : x ∈ Set.Ioo 0 π) :
    amp G S v i x p = sin x + traffic (free G S v i) p *
      ((Angle.rad (1/2) x-sin x)/2) := by
  have hh := amp_sq G S v i hx p
  have hv := amp_nn G S v i hx p
  have hs := sin_pos_of_mem_Ioo hx
  rw [h,Nat.cast_ofNat] at hh
  rcases two_values hp (free_sub G S v i) h with h1|h1
  · rw [h1] at hh ⊢
    nlinarith only [hv,hh,hs]
  · rw [h1] at hh ⊢
    have h2 : 0 ≤ Angle.rad (1/2) x := sqrt_nonneg _
    have h3 : Angle.rad (1/2) x^2 = sin x^2+1/2*cos x^2 := sq_sqrt (by positivity)
    nlinarith only [hv,hh,h2,h3]

theorem two_ratio {d a : ℕ} (ha : 2 ≤ a) (hd : a ≤ d) :
    (2:ℝ)^2*Port.z a 2 ≤ 2*(1-1/((d:ℝ)-1)) := by
  have h : 2 ≤ (a:ℝ) := by exact_mod_cast ha
  have h1 : (a:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (a:ℝ)-1 := by linarith
  have hq : 0 < (d:ℝ)-1 := by linarith
  rw [Port.z,Nat.cast_ofNat]
  field_simp
  linarith

theorem average_two {d : ℕ} (hy : Allowed G (S.erase v) Y) (hi : i ∈ near G S v)
    (hq : q G S v i = 2) (hd : deg G i ≤ d) (hx : x ∈ Set.Ioo 0 π) :
    ∑ p ∈ keep (nbr G i) (Y i), amp G S v i x p ≤
      (keep (nbr G i) (Y i)).card * Angle.blend (1/((d:ℝ)-1)) x := by
  have ha : 2 ≤ deg G i := hq ▸ q_le G S v i
  have ht := first_moment hy hi
  rw [intensity,hq,Nat.cast_ofNat,mul_assoc] at ht
  have hb := ht.trans (mul_le_mul_of_nonneg_left (two_ratio ha hd) (by positivity))
  have he (p : V → V) (hp : p ∈ keep (nbr G i) (Y i)) := amp_two hq (mem_keep.mp hp).1 hx
  have h0 : 0 ≤ (Angle.rad (1/2) x - sin x)/2 := by
    linarith only [Angle.sin_le_rad (by norm_num : (0:ℝ) ≤ 1/2) x]
  rw [sum_congr rfl he,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,Angle.blend]
  linarith only [mul_le_mul_of_nonneg_right hb h0]

end Schrijver.Loop

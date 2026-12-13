import Schrijver.Integrate
import Schrijver.Mixed

/-! # First moments give the square-root bound -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

theorem sqrt_bound {A : Type} {P : Finset A} {f : A → ℝ} {b : ℝ} (hb : 0 < b)
    (hh : ∑ x ∈ P, (f x)^2 ≤ P.card*b^2) : ∑ x ∈ P, f x ≤ P.card*b := by
  have hl : ∑ x ∈ P, 2*b*f x ≤ ∑ x ∈ P, ((f x)^2+b^2) :=
    sum_le_sum (fun x _ => by linarith only [sq_nonneg (f x-b)])
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hl
  apply le_of_mul_le_mul_left _ hb
  linarith only [hh,hl]

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}
  {Y : Row V} {x : ℝ}

def intensity (G : SimpleGraph V) (S : Finset V) (v i : V) :=
  Port.z (deg G i) (q G S v i)

def amp (G : SimpleGraph V) (S : Finset V) (v i : V) (x : ℝ) (p : V → V) :=
  sin x * cap G S v i p (slope x)

theorem amp_nn (G : SimpleGraph V) (S : Finset V) (v i : V) (hx : x ∈ Set.Ioo 0 π)
    (p : V → V) : 0 ≤ amp G S v i x p :=
  mul_nonneg (sin_pos_of_mem_Ioo hx).le (sqrt_nonneg _)

theorem intensity_nn (h : i ∈ near G S v) : 0 ≤ intensity G S v i :=
  Port.z_nn (q_le _ _ _ _) (q_pos h)

theorem amp_sq (G : SimpleGraph V) (S : Finset V) (v i : V) (hx : x ∈ Set.Ioo 0 π)
    (p : V → V) :
    amp G S v i x p ^ 2 =
      sin x^2 + traffic (free G S v i) p * (cos x/q G S v i)^2 := by
  have hp := sin_pos_of_mem_Ioo hx
  have hh := traffic_nn (free G S v i) p
  rw [amp,mul_pow,cap,sq_sqrt (by positivity),slope,div_pow,div_pow,sq_abs,div_pow]
  field_simp

theorem free_remaining (hy : Allowed G (S.erase v) Y) (i : V) :
    free G S v i ⊆ nbr G i \ Y i := by
  intro j hj
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
  exact mem_sdiff.mpr ⟨h1,fun h => h2 (hy.sub i h)⟩

theorem first_moment (hy : Allowed G (S.erase v) Y) (h : i ∈ near G S v) :
    ∑ p ∈ keep (nbr G i) (Y i), traffic (free G S v i) p ≤
      (keep (nbr G i) (Y i)).card * (q G S v i:ℝ)^2*intensity G S v i :=
  conditional (hy.sub_nbr i) (free_remaining hy i) ⟨v,marked h⟩

theorem average_amp (hy : Allowed G (S.erase v) Y) (h : i ∈ near G S v)
    (hx : x ∈ Set.Ioo 0 π) :
    ∑ p ∈ keep (nbr G i) (Y i), amp G S v i x p ≤
      (keep (nbr G i) (Y i)).card * Angle.rad (intensity G S v i) x := by
  have hz := intensity_nn h
  have hp := sin_pos_of_mem_Ioo hx
  have hq : 0 < (q G S v i : ℝ) := by exact_mod_cast q_pos h
  apply sqrt_bound (by unfold Angle.rad; positivity)
  simp_rw [amp_sq _ _ _ _ hx]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,Angle.rad,sq_sqrt (by positivity)]
  have hm := mul_le_mul_of_nonneg_right (first_moment hy h) (sq_nonneg (cos x/q G S v i))
  field_simp at hm ⊢
  linarith only [hm]

end Schrijver.Loop

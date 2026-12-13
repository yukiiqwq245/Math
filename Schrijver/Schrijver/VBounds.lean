import Schrijver.Decompose

/-! # The first half of (14) -/
noncomputable section
namespace Schrijver.Profile
open Real Harmonic

theorem V_low {D : ℕ} (hd : 17 ≤ D) (he : Even (D+1)) :
    1/4 < V (D+1) := by
  have hp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
  obtain ⟨_,ht,hh⟩ := harmonic_bounds hd
  have hj := (J_bds hd).2
  have hk := lower_kappa hd
  let y := 1/(D:ℝ)
  have hy : 0 < y := by unfold y; positivity
  have h1 : y*(1/3) ≤ y*(H D/2+kappa D-J D-1/3) :=
    mul_le_mul_of_nonneg_left (by linarith) hy.le
  have h2 : 0 ≤ y^2*(3*H D/2+kappa D-J D-1/24) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have h3 : 0 ≤ y^3*(H D/2-1/24) := mul_nonneg (by positivity) (by linarith)
  unfold y at h1 h2 h3
  rw [V_formula hp]
  linarith only [h1,h2,h3,ht,(center_bounds hd he).1]

theorem V_high {D : ℕ} (hd : 17 ≤ D) (he : Even (D+1)) :
    let x := log ((D:ℝ)+1)
    let y := 1/(D:ℝ)
    V (D+1) < 26/100+(x/2-3/4)*y+2*(x+6/10)*y^2 := by
  have hp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hd' : 17 ≤ (D:ℝ) := by exact_mod_cast hd
  obtain ⟨ht,_,hh⟩ := harmonic_bounds hd
  have hj := (J_bds hd).1
  have hk := upper_kappa hd
  have hx := upper_x hd
  let x := log ((D:ℝ)+1)
  let y := 1/(D:ℝ)
  have hy : 0 < y := by unfold y; positivity
  have hy1 : y ≤ 1 := (div_le_one hp).mpr (by linarith)
  have h1 : y*(H D/2+kappa D-J D-1/3) ≤ y*(x/2-3/4+23/100) := by
    apply mul_le_mul_of_nonneg_left _ hy.le
    unfold x
    linarith
  have h2 : y^2*(3*H D/2+kappa D-J D-1/24) ≤ y^2*(3*H D/2) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h3 : y^3*(H D/2-1/24) ≤ y^2*(H D/2) := by
    rw [pow_succ y 2,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (mul_le_of_le_one_left (by linarith) hy1).trans (by linarith)
  have h4 := mul_le_mul_of_nonneg_left hx.le (sq_nonneg y)
  unfold x at h1
  unfold y at h1 h2 h3 h4
  dsimp only
  rw [V_formula hp]
  linarith only [h1,h2,h3,h4,ht,(center_bounds hd he).2,sq_nonneg (1/(D:ℝ))]

theorem high_end {D : ℝ} (hd : 17 ≤ D) :
    let x := log (D+1)
    let y := 1/D
    26/100+(x/2-3/4)*y+2*(x+6/10)*y^2 < 1/3 := by
  have hp : 0 < D := by linarith
  have hx := (Est.range18 (by linarith : 18 ≤ D+1)).2
  dsimp only
  let u := 3+(D+1-18)/18
  refine lt_of_le_of_lt (b:=26/100+(u/2-3/4)*(1/D)+2*(u+6/10)*(1/D)^2) ?_ ?_
  · gcongr
  · unfold u
    field_simp
    rw [← sub_pos]
    obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hd
    ring_nf
    positivity

theorem V_bounds {d : ℕ} (hd : 18 ≤ d) (he : Even d) :
    1/4 < V d ∧ V d < 1/3 := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h : 17 ≤ D := by omega
  exact ⟨V_low h he,(V_high h he).trans (high_end (by exact_mod_cast h : 17 ≤ (D:ℝ)))⟩

end Schrijver.Profile

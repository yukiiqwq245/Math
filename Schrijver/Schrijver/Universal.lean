import Schrijver.AllTests

/-! # Uniform scalar statements including the two low endpoints -/
noncomputable section
namespace Schrijver.Scalar
open Real

theorem dec_by_two {f : ℕ → ℝ} (step : ∀ k : ℕ, 4 ≤ k → Even k → f k < f (k-2))
    {d a : ℕ} (ha : 2 ≤ a) (had : a ≤ d) (he : Even a) (hd : Even d) :
    f d ≤ f a := by
  obtain ⟨m,hm⟩ := he
  obtain ⟨n,hn⟩ := hd
  have h : m ≤ n := by omega
  subst d
  clear had
  induction n,h using Nat.le_induction with
  | base => exact hm ▸ le_rfl
  | succ n hn ih =>
    have hs := step (n+1+(n+1)) (by omega) ⟨n+1,rfl⟩
    rw [show n+1+(n+1)-2 = n+n by omega] at hs
    exact hs.le.trans ih

theorem beta_mono {d a : ℕ} (ha : 2 ≤ a) (had : a ≤ d) (he : Even a) (hd : Even d) :
    beta d ≤ beta a :=
  dec_by_two (fun _ hk he' => sub_pos.mp ((tests hk he').nonneg hk).2) ha had he hd

theorem sum_mono {d a : ℕ} (ha : 2 ≤ a) (had : a ≤ d) (he : Even a) (hd : Even d) :
    beta d+smallR d ≤ beta a+smallR a :=
  dec_by_two (f:=fun k => beta k+smallR k) (fun _ hk he' => (tests hk he').fall)
    ha had he hd

theorem sign {d : ℕ} (hd : 2 ≤ d) (he : Even d) : 0 ≤ alpha d ∧ 0 < beta d := by
  by_cases h : 4 ≤ d
  · exact ⟨((tests h he).nonneg h).1.le,(tests h he).pos⟩
  obtain ⟨m,hm⟩ := he
  have hd' : d = 2 := by omega
  rw [hd',at_two.1,at_two.2.2.1]
  exact ⟨le_rfl,by linarith [log_two_gt_d9]⟩

theorem pairs {d : ℕ} (hd : 4 ≤ d) (he : Even d) :
    max (alpha d + beta d) (2*alpha d + beta d - smallR d) < log (4/3) ∧
    alpha d + 2*(beta d - smallR d) < Angle.W 2 (z d) ∧
    2*(alpha d + beta d - smallR d) <
      -log (Angle.mom Angle.one (Angle.blend (1/((d:ℝ)-1))) 2) := by
  rw [Angle.Wtwo (Angle.z_bounds (by omega : 2 ≤ d)).1]
  simpa only [Angle.mom,Angle.one,one_mul,Angle.blend_second] using (tests hd he).pairs hd

theorem all_endpoints {d : ℕ} (hd : 4 ≤ d) (he : Even d) :
    d*Real.log (M d) < 7/12 ∧ 7/12 < d*beta d - d*alpha d + d*smallR d :=
  ⟨mixed_bound hd he,(tests hd he).endpt⟩

end Schrijver.Scalar

namespace Schrijver.Angle
open Real Scalar

theorem all_full_open {D s B t : ℕ} (hd : 4 ≤ D+1) (he : Even (D+1))
    (hs : 1 ≤ s) (hb : s ≤ B) (hd' : s ≤ D) (ht : 2 ≤ t) (hu : t ≤ D+1) :
    alpha (D+1) + t*beta (D+1) <
      W t (Open.Z B s) + t*Open.step B s :=
  full_open hd he (tests hd he) hs hd' hb ht hu

theorem all_double {d t : ℕ} (hd : 4 ≤ d) (he : Even d) (ht : 2 ≤ t) (hu : t ≤ d) :
    2*alpha d + t*(beta d - smallR d) <
      -log (mom one (blend (1/((d:ℝ)-1))) t) :=
  double hd he (tests hd he) ht hu

end Schrijver.Angle

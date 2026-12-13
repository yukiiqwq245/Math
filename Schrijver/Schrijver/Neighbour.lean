import Schrijver.FullGain

/-! # Full-vertex comparisons at the actual neighbour parameters -/
noncomputable section
namespace Schrijver.Angle
open Real Scalar

theorem neighbour {D s B : ℕ} (hs : 1 ≤ s) (hd : s ≤ D) (hb : s ≤ B) :
    (0 ≤ Open.Z B s ∧ Open.Z B s ≤ z (D+1)) ∧
    Open.G (Open.Z B s) + (D:ℝ)*smallR (D+1) ≤
      Open.G (z (D+1)) + (D:ℝ)*Open.step B s := by
  have hs1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hd1 : (s:ℝ) ≤ D := by exact_mod_cast hd
  have hb1 : (s:ℝ) ≤ B := by exact_mod_cast hb
  have hp : 0 < (D:ℝ) := by linarith
  have hq : 0 < (s:ℝ) := by linarith
  have hh : 1 ≤ D := hs.trans hd
  have he : (z (D+1):ℝ) = Open.Z D D := by
    rw [← last_arg hh,Open.arg]
    field_simp
  rw [he,← r_step hh]
  refine ⟨⟨Open.Z_nn hs1 hb1,(Open.Z_decr hs1 le_rfl hb1).trans ?_⟩,?_⟩
  · unfold Open.Z
    rw [show (s:ℝ)+2-s = 2 by ring,show (D:ℝ)+2-D = 2 by ring]
    field_simp
    linarith
  · have hu := Open.vertex hs hd le_rfl hb
    have hv := Open.sharp_vertex (D:=D) hh
    rw [mul_div_cancel_left₀ _ hp.ne'] at hu hv
    field_simp at hu hv
    linarith only [hu,hv]

theorem full_open {D s B t : ℕ} (hD : 4 ≤ D+1) (he : Even (D+1))
    (h : Tests (D+1)) (hs : 1 ≤ s) (hd : s ≤ D) (hb : s ≤ B)
    (ht : 2 ≤ t) (hu : t ≤ D+1) :
    alpha (D+1) + t*beta (D+1) <
      W t (Open.Z B s) + t*Open.step B s := by
  obtain ⟨⟨hl,hr⟩,hf⟩ := neighbour hs hd hb
  have hg : Open.G (Open.Z B s) + ((↑(D+1:ℕ):ℝ)-1)*smallR (D+1) ≤
    Open.G (z (D+1)) + ((↑(D+1:ℕ):ℝ)-1)*Open.step B s := by
    push_cast
    simpa only [add_sub_cancel_right] using hf
  linarith only [single hD he h ht hu hl hr hg]

theorem finite_full_open {D s B t : ℕ}
    (hdg : 4 ≤ D+1 ∧ D+1 ≤ 18 ∧ Even (D+1))
    (hs : 1 ≤ s) (hd : s ≤ D) (hb : s ≤ B) (ht : 2 ≤ t) (hu : t ≤ D+1) :
    alpha (D+1) + t*beta (D+1) <
      W t (Open.Z B s) + t*Open.step B s :=
  full_open hdg.1 hdg.2.2 (finite_tests hdg) hs hd hb ht hu

theorem finite_double {d t : ℕ} (hd : 4 ≤ d ∧ d ≤ 18 ∧ Even d)
    (ht : 2 ≤ t) (hu : t ≤ d) :
    2*alpha d + t*(beta d - smallR d) <
      -log (mom one (blend (1/((d:ℝ)-1))) t) :=
  double hd.1 hd.2.2 (finite_tests hd) ht hu

end Schrijver.Angle

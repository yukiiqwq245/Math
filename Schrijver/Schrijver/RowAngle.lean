import Schrijver.FullLog
import Schrijver.Delete

/-! # An angular moment with exactly one free end -/
noncomputable section
namespace Schrijver.Angle
open Real Finset
open scoped Classical

open Scalar


def lastPrice (d : ℕ) := Open.pot (↑(d-1:ℕ)) (d-1)
def edgeMoment (x : ℝ) (j : ℕ) := log (angular (j+1) j x)

theorem edge_id (x : ℝ) (j : ℕ) : angular (j+1) j x = mom sin (rad x) j := by
  unfold angular kernel mom rad
  simp only [Nat.add_sub_cancel_left,pow_one]

theorem edge_convex {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    2*edgeMoment x (j+1) ≤ edgeMoment x j + edgeMoment x (j+2) := by
  have hh : MomentHyp sin (rad x) :=
    ⟨continuous_sin,rad_cont _,fun _ ht => (sin_pos_of_mem_Ioo ht).le,
     fun _ _ => sqrt_nonneg _,fun k => by rw [← edge_id]; exact angular_pos (by omega) hx⟩
  simp only [edgeMoment,edge_id]
  exact logconvex hh j

theorem edge_zero (x : ℝ) : edgeMoment x 0 = log (H 1) := by
  simp [edgeMoment,edge_id,mom,H]

theorem edge_bound {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) (j : ℕ) :
    edgeMoment x j ≤ log (H (j+1)) + Open.G x := by
  by_cases hj : j = 0
  · rw [hj,edge_zero]
    exact le_add_of_nonneg_right (Open.nn hx hu)
  have hp : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  have h := (log_bound (by omega : 1 ≤ j) (by omega : j < j+1) hx hu).1
  rw [Nat.cast_succ,add_sub_cancel_right,mul_div_cancel_left₀ _ hp,
    log_div (angular_pos (by omega) hx).ne' (H_pos _).ne'] at h
  rw [edgeMoment]
  linarith only [h]

structure RowTerm (d : ℕ) (x b : ℝ) : Prop where
  lower : 0 ≤ x
  upper : x < 1
  first : Open.G x ≤ lastPrice d + ((d:ℝ)-1)*b
  second : Open.G x ≤ lastPrice d + ((d:ℝ)-1)*smallR d

theorem row_term {D s B : ℕ} (hD : 1 ≤ D) (hs : 1 ≤ s) (hd : s ≤ D) (hb : s ≤ B) :
    RowTerm (D+1) (Open.Z B s) (Open.step B s) := by
  obtain ⟨⟨hx,hu⟩,_⟩ := neighbour hs hd hb
  have hp : 0 < (D:ℝ) := by exact_mod_cast hD
  have hz := (z_bounds (by omega : 2 ≤ D+1)).2.trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have hh := Open.vertex hs hd le_rfl hb
  rw [mul_div_cancel_left₀ _ hp.ne'] at hh
  have h1 := Open.sharp_vertex (D:=D) hD
  rw [mul_div_cancel_left₀ _ hp.ne', r_step hD] at h1
  have he : Open.Z D D = z (D+1) := by
    rw [← last_arg hD,Open.arg,mul_div_cancel_left₀ _ hp.ne']
  rw [he] at h1
  have h2 := Open.inc hu hz
  field_simp at hh h1
  refine ⟨hx,hu.trans_lt hz,?_,?_⟩ <;>
    simp only [lastPrice,Nat.add_sub_cancel,Nat.cast_succ,add_sub_cancel_right]
  · linarith only [hh]
  · linarith only [h1,h2]

end Schrijver.Angle

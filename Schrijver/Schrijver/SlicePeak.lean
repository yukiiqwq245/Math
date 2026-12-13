import Schrijver.LayerLevels

/-! # Normalizing one-dimensional slices by their suprema -/
noncomputable section
namespace Schrijver.Marginal
open Real Finset
open scoped Classical

open MeasureTheory
open scoped ENNReal
open Schrijver.Circular

variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}

def peak (f : ℝ → ℝ) := sSup (f '' interval)

def lowerCap (f : ℝ → ℝ) (M : ℝ) (x : ℝ) := min (f x / M) 1

theorem Test.peak_upper (hf : Test f) (hx : x ∈ interval) : f x ≤ peak f := by
  obtain ⟨M,hM⟩ := hf.bd
  have hh : BddAbove (f '' interval) := by
    refine ⟨M,?_⟩
    rintro _ ⟨y,_,rfl⟩; exact hM _
  exact le_csSup hh (Set.mem_image_of_mem _ hx)

theorem Test.peak_pos (hf : Test f) (hp : 0 < ∫ x, f x ∂uniform) : 0 < peak f := by
  have hh : (∫ x, f x ∂uniform) ≤ ∫ _ : ℝ, peak f ∂uniform := by
    apply integral_mono_ae hf.int (integrable_const _)
    filter_upwards [ae_uniform] with x hx
    exact hf.peak_upper hx
  simpa using hp.trans_le hh

theorem Test.cap (hf : Test f) (ha : 0 < A) : Test (lowerCap f A) :=
  ⟨(hf.meas.div_const _).min measurable_const,
    fun x => le_min (div_nonneg (hf.nn x) ha.le) zero_le_one,
    1,fun _ => min_le_right _ _⟩

theorem Test.cap_area (hf : Test f) (ha : 0 < A) :
    (∫ x, lowerCap f A x ∂uniform) ≤ (∫ x, f x ∂uniform)/A := by
  rw [← integral_div]
  exact integral_mono (hf.cap ha).int (hf.int.div_const A) (fun _ => min_le_left _ _)

theorem Test.peak_area (hf : Test f) (ha : 0 < peak f) :
    (∫ x, lowerCap f (peak f) x ∂uniform) = (∫ x, f x ∂uniform)/peak f := by
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_uniform] with x hx
  exact min_eq_left ((div_le_one ha).mpr (hf.peak_upper hx))

theorem cap_set (ha : 0 < A) (ht : t ≤ 1) : highSet (lowerCap f A) t = highSet f (t*A) := by
  ext x
  simp only [highSet,lowerCap,Set.mem_inter_iff,Set.mem_ofPred_eq,le_min_iff,ht,and_true,
    le_div_iff₀ ha]

theorem level_exists (ha : 0 < peak f) (ht : t < 1) :
    (highSet (lowerCap f (peak f)) t).Nonempty := by
  rw [cap_set ha ht.le]
  have hx : (f '' interval).Nonempty := Set.Nonempty.image f
    (Set.nonempty_Ioo.mpr (by linarith [pi_pos]))
  by_contra hh
  have hp : peak f ≤ t * peak f := by
    apply csSup_le hx
    rintro _ ⟨x,hx,rfl⟩
    exact le_of_not_ge fun he => hh ⟨x,he,hx⟩
  exact hp.not_gt (mul_lt_of_lt_one_left ha ht)

end Schrijver.Marginal

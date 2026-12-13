import Schrijver.RefreshThree
import Mathlib.MeasureTheory.Integral.Layercake

/-! # Lengths of interpolated level sets on a bounded interval -/
noncomputable section
namespace Schrijver.Marginal
open Real Finset
open scoped Classical

open MeasureTheory
open scoped ENNReal
open Schrijver.Circular

variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}

variable {U W Z : Set ℝ}

theorem interval_span (hu : U ⊆ interval) (hne : U.Nonempty) (ha : 0 < a)
    (hh : ∀ x ∈ U, ∀ y ∈ U, a*(x-y) + b ≤ C) : a * volume.real U + b ≤ C := by
  have hsup : BddAbove U := ⟨π/2,fun x hx => (hu hx).2.le⟩
  have hinf : BddBelow U := ⟨-(π/2),fun x hx => (hu hx).1.le⟩
  have hs : U ⊆ Set.Icc (sInf U) (sSup U) :=
    fun _ hx => ⟨csInf_le hinf hx,le_csSup hsup hx⟩
  have he := measureReal_mono (μ:=volume) hs (by rw [Real.volume_Icc]; finiteness)
  have hl : sInf U ≤ sSup U := by obtain ⟨x,hx⟩ := hne; exact (hs hx).1.trans (hs hx).2
  rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hl)] at he
  have hu' : sSup U ≤ (C-b)/a + sInf U := by
    refine csSup_le hne fun x hx => ?_
    rw [← sub_le_iff_le_add']
    apply le_csInf hne
    intro y hy
    have hh' : x-y ≤ (C-b)/a :=
      (le_div_iff₀ ha).mpr (by linarith only [hh x hx y hy])
    linarith only [hh']
  have ht : volume.real U ≤ (C-b)/a := by linarith only [he,hu']
  linarith only [(le_div_iff₀ ha).mp ht]

theorem level_length (hu : U ⊆ interval) (hw : W ⊆ interval) (hz : Z ⊆ interval)
    (hn : U.Nonempty) (hm : W.Nonempty) (ha : 0 < a) (hb : 0 < b)
    (hc : Convex ℝ Z) (hi : ∀ x ∈ U, ∀ y ∈ W, a*x+b*y ∈ Z) :
    a * volume.real U + b * volume.real W ≤ volume.real Z := by
  refine interval_span hu hn ha fun x hx u hu' => ?_
  rw [add_comm]
  refine interval_span hw hm hb fun y hy v hv => ?_
  have ht : Set.Icc (a*u+b*v) (a*x+b*y) ⊆ Z :=
    hc.ordConnected.out (hi u hu' v hv) (hi x hx y hy)
  have he := measureReal_mono (μ:=volume) ht
    ((measure_mono hz).trans_lt (by rw [interval,Real.volume_Ioo]; finiteness)).ne
  rw [Real.volume_real_Icc] at he
  linarith only [(le_max_left _ _).trans he]

theorem blend_mem (hx : x ∈ interval) (hy : y ∈ interval) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a+b = 1) : a*x+b*y ∈ interval :=
  convex_Ioo _ _ hx hy ha hb he

end Schrijver.Marginal

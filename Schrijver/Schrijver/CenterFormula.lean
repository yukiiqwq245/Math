import Schrijver.CircleSpread
import Schrijver.Recenter

/-! # Separating the Gaussian center by scalar Fubini and translation -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {c t : ℝ}

def headMass (G : SimpleGraph V) (S : Finset V) (i : V) (x : V → ℝ) :=
  localMass G 0 S (Function.update x i 0)

def J (G : SimpleGraph V) (S : Finset V) (i : V) := ∫ x, headMass G S i x ∂box V

theorem head_eq (G : SimpleGraph V) (S : Finset V) (i : V) (x : V → ℝ) :
    headMass G S i x = if short S (Function.update x i 0)
      then form G S (Function.update x i 0) else 0 := by
  simp [headMass,localMass]

omit [Fintype V] in
theorem short_translate (h : ∀ i ∈ S, y i = x i + t) :
    short S y ↔ short S x := by
  have he (i) (hi : i ∈ S) (j) (hj : j ∈ S) : y i-y j = x i-x j := by
    rw [h _ hi,h _ hj]; ring
  exact ⟨fun hs i hi j hj => (he i hi j hj) ▸ hs _ hi _ hj,
    fun hs i hi j hj => (he i hi j hj).symm ▸ hs _ hi _ hj⟩

theorem form_translate (G : SimpleGraph V) (h : ∀ i ∈ S, y i = x i + t) :
    form G S y = form G S x := by
  refine prod_congr rfl fun a ha => ?_
  rw [arc,arc,h _ (mem_web ha).1,h _ (mem_web ha).2.1,add_sub_add_right_eq_sub]

theorem centered_integral (G : SimpleGraph V) (hi : i ∈ S) (c : ℝ) (x : V → ℝ) :
    (∫ t, localMass G c S (Function.update (translate (S.erase i) t x) i t) ∂line) =
      width c / S.card * headMass G S i x := by
  let y := Function.update x i 0
  let z := fun t => Function.update (translate (S.erase i) t x) i t
  have hh (t : ℝ) (j) (hj : j ∈ S) : z t j = y j + t := by
    by_cases he : j = i
    · subst j; simp [y,z]
    simp [z,y,translate,he,hj]
  have he (t : ℝ) :
      localMass G c S (z t) = exp (-c*((∑ j ∈ S, y j) + S.card*t)^2)*headMass G S i x := by
    have ha : ∑ j ∈ S, z t j = (∑ j ∈ S, y j) + S.card*t := by
      rw [sum_congr rfl (hh t),sum_add_distrib,sum_const,nsmul_eq_mul]
    rw [localMass,short_translate (hh t),form_translate G (hh t),ha,head_eq]
    by_cases hs : short S y
    · rw [if_pos hs,if_pos hs]
    · rw [if_neg hs,if_neg hs,mul_zero]
  change (∫ t, localMass G c S (z t) ∂line) = _
  simp_rw [he]
  rw [integral_mul_const,bell_shift _ _ (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩))]

theorem head_zero (G : SimpleGraph V) (hi : i ∈ S) (hx : x ∉ cube (S.erase i)) :
    headMass G S i x = 0 := by
  rw [head_eq,if_neg]
  intro h
  apply hx
  rw [mem_cube]
  intro j hj
  obtain ⟨hn,hj⟩ := mem_erase.mp hj
  have hs := h _ hj _ hi
  rw [Function.update_self,Function.update_of_ne hn,sub_zero] at hs
  exact abs_lt.mp hs

theorem center_formula (G : SimpleGraph V) (hi : i ∈ S) (hc : 0 < c) :
    (∫ x, localMass G c S x ∂region S) = width c / S.card * J G S i := by
  rw [integrate_shifted hi (mass_measurable G c S)
    (full_integrable _ hc (card_pos.mpr ⟨i,hi⟩))]
  simp_rw [centered_integral G hi]
  rw [integral_const_mul,J,← restrict_region (S.erase i),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => head_zero G hi)]

end Schrijver.Circular

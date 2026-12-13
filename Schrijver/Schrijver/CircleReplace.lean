import Schrijver.BoxLower

/-! # Refreshing a coordinate from an independent measure -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {μ ν : V → Measure ℝ} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]

theorem replacement (i : V) (ρ : Measure ℝ) [SigmaFinite ρ]
    (hi : μ i Set.univ = 1) (ht : ν i = ρ) (he : ∀ j, j ≠ i → ν j = μ j) :
    MeasurePreserving (fun p : ℝ × (V → ℝ) => Function.update p.2 i p.1)
      (ρ.prod (Measure.pi μ)) (Measure.pi ν) := by
  let f := fun p : ℝ × (V → ℝ) => Function.update p.2 i p.1
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases hh : j = i
    · subst j
      simpa only [f,Function.update_self] using
        (measurable_fst : Measurable (fun p : ℝ × (V → ℝ) => p.1))
    · simp only [f,Function.update_of_ne hh]
      fun_prop
  refine ⟨hf,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  let u := fun j => if j = i then (Set.univ : Set ℝ) else s j
  have eq : f ⁻¹' Set.univ.pi s = s i ×ˢ (Set.univ.pi u) := by
    ext ⟨t,x⟩
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_univ_pi,f,u]
    constructor
    · intro h
      refine ⟨by simpa using h i,fun j => ?_⟩
      by_cases hj : j = i
      · simp [hj]
      simpa only [if_neg hj,Function.update_of_ne hj] using h j
    · rintro ⟨h,k⟩ j
      by_cases hj : j = i
      · subst j; simpa using h
      simpa only [if_neg hj,Function.update_of_ne hj] using k j
  change (Measure.map f _ : Measure (V → ℝ)) _ = _
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs),eq,Measure.prod_prod,Measure.pi_pi,
    ← prod_erase_mul _ (fun j => μ j (u j)) (mem_univ i),
    ← prod_erase_mul _ (fun j => ν j (s j)) (mem_univ i),show u i = Set.univ by simp [u],
    hi,mul_one,ht,mul_comm]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  simp only [u,if_neg (mem_erase.mp hj).1,he _ (mem_erase.mp hj).1]

end Schrijver.Circular

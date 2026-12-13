import Schrijver.Outside

/-! # Lower and upper bounds obtained after pinning an angle -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

theorem distinct_web {p : V × V} (ha : p ∈ web (S.erase i)) :
    i ≠ p.1 ∧ i ≠ p.2 ∧ p.1 ≠ p.2 := by
  obtain ⟨ha,hb,hc⟩ := mem_web ha
  exact ⟨(mem_erase.mp ha).1.symm,(mem_erase.mp hb).1.symm,hc⟩

theorem head_integrable (G : SimpleGraph V) (S : Finset V) (i : V) :
    Integrable (headMass G S i) (box V) :=
  bounded_integral (f:=headMass G S i)
    ((mass_measurable G 0 S).comp (by fun_prop)) (fun _ _ => mass_bound G le_rfl S _)

theorem error_term (G : SimpleGraph V) (S : Finset V) (i : V) :
    Integrable (errorAt G S i) (box V) ∧
    (∫ x, errorAt G S i x ∂box V) = costOutside G S i := by
  have he (p : V × V) (hp : p ∈ web (S.erase i)) :
      Integrable (fun x => dark G S i p.1 p.2 (Function.update x i 0)) (box V) := by
    obtain ⟨ha,hb,hc⟩ := distinct_web hp
    exact ((dark_circle G S ha hb hc).pin i 0).int
  constructor
  · exact integrable_finsetSum _ he
  unfold errorAt costOutside
  rw [integral_finsetSum _ he]
  apply sum_congr rfl
  intro p hp
  obtain ⟨ha,hb,hc⟩ := distinct_web hp
  exact (part_pin G S ha hb hc).symm

theorem I_estimate (G : SimpleGraph V) (S : Finset V) (i : V) :
    I G S ≤ J G S i + costOutside G S i := by
  obtain ⟨he,hh⟩ := error_term G S i
  have hn := head_integrable G S i
  rw [I_pin G S i,J,← hh,← integral_add hn he]
  apply integral_mono_ae (((absolute_circle G S).pin i 0).int) (hn.add he)
  filter_upwards [ae_inside V] with x hx
  exact (short_abs G S i hx).1

theorem signed_estimate (he : EvenDegrees G) (i : V) :
    J G univ i ≤ signed G + costOutside G univ i := by
  obtain ⟨ht,hh⟩ := error_term G univ i
  have hn := ((signed_circle he).pin i 0).int
  rw [signed_pin he i,J,← hh,← integral_add hn ht]
  apply integral_mono_ae (head_integrable G univ i) (hn.add ht)
  filter_upwards [ae_inside V] with x hx
  exact (short_abs G univ i hx).2

end Schrijver.Circular

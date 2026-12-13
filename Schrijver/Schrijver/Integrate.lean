import Schrijver.TerminalFn

/-! # Averaging over a fixed internal edge subset -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

theorem product_sum {V W : Type} [Fintype V] (N : Finset V) (P : V → Finset W)
    (w : V → W → ℝ) (g : V → ℝ)
    (hn : ∀ i ∈ N, ∀ j ∈ P i, 0 ≤ w i j)
    (hb : ∀ i ∈ N, ∑ j ∈ P i, w i j ≤ (P i).card*g i) :
    ∑ m ∈ Fintype.piFinset P, ∏ i ∈ N, w i (m i) ≤
    (Fintype.piFinset P).card*∏ i ∈ N, g i := by
  let h := fun i j => if i ∈ N then w i j else (1:ℝ)
  let k := fun i => if i ∈ N then g i else (1:ℝ)
  have h1 (m : V → W) : (∏ i ∈ N, w i (m i)) = ∏ i, h i (m i) := by
    have he := prod_filter (s:=univ) (fun i => i ∈ N) (fun i => w i (m i))
    have hh : univ.filter (fun i => i ∈ N) = N := by ext; simp
    rw [hh] at he
    exact he
  have h2 : (∏ i ∈ N, g i) = ∏ i, k i := by
    have he := prod_filter (s:=univ) (fun i => i ∈ N) g
    have hh : univ.filter (fun i => i ∈ N) = N := by ext; simp
    rw [hh] at he
    exact he
  simp_rw [h1]
  rw [← prod_univ_sum P h,Fintype.card_piFinset,Nat.cast_prod,h2,← prod_mul_distrib]
  apply prod_le_prod
  · intro i _
    apply sum_nonneg
    intro j hj
    by_cases hi : i ∈ N
    · simpa [h,hi] using hn i hi j hj
    · simp [h,hi]
  · intro i _
    by_cases hi : i ∈ N
    · simpa [h,k,hi] using hb i hi
    · simp [h,k,hi]

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}

theorem integrate (he : EvenDegrees G) {K : ℝ → ℝ} (hk : Continuous K)
    (hb : ∀ Y ∈ codes G (S.erase v), ∀ x ∈ Set.Ioo 0 π,
      ∑ m ∈ used G Y, terminalFn G S v m x ≤ (used G Y).card*K x) :
    Angle.H (deg G v)*F G S ≤ F G (S.erase v)*Angle.mean K := by
  have h (Y : Row V) (hy : Y ∈ codes G (S.erase v)) :
      ∑ m ∈ used G Y, Angle.H (deg G v)*terminalSum G S v m ≤
        ∑ _m ∈ used G Y, Angle.mean K := by
    have hc : Continuous (fun x => ∑ m ∈ used G Y, terminalFn G S v m x) :=
      continuous_finsetSum _ fun _ _ => terminal_cont _ _ _ _
    have hi := Angle.mean_mono hc (by fun_prop) (hb Y hy)
    rw [Angle.mean_sum _ _ (fun _ => terminal_cont _ _ _ _),Angle.mean_mul] at hi
    have hf (m : Sys V) (hm : m ∈ used G Y) := integral_terms he (mem_used.mp hm).1 S v
    rw [sum_congr rfl hf] at hi
    rw [sum_const,nsmul_eq_mul]
    exact hi
  have hl := sum_le_sum h
  rw [← ways_weighted G (S.erase v) (fun m => Angle.H (deg G v)*terminalSum G S v m),
    ← ways_weighted G (S.erase v) (fun _ => Angle.mean K)] at hl
  have h1 (m : Sys V) : ways G (S.erase v) m * (Angle.H (deg G v) * terminalSum G S v m) =
      Angle.H (deg G v)*(ways G (S.erase v) m*terminalSum G S v m) := by ring
  simp_rw [h1] at hl
  rw [← mul_sum,← deletion he,← sum_mul] at hl
  rw [F,F,← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hl (by positivity)

end Schrijver.Loop

import Schrijver.TargetRow
import Schrijver.FirstPair

/-! # The cost of joining two prescribed ends -/
noncomputable section
namespace Schrijver.Network
open Real Finset Port
open scoped Classical

variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
  {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}


variable {W : Finset V}

/-- The added edge has a marked end at i and j. Iterating the first
partner identities proves the same bound as following the path. -/
theorem reach (hl : 1 ≤ l) (h : Ready g c p E W i j l z) :
    source g c p E i j ≤ rate l z i j * mass g c p E := by
  induction E using Finset.strongInductionOn generalizing c i with
  | _ E ih =>
    have hh := h.here
    have hd : 2 ≤ c i := by omega
    have hq : (1:ℝ) < c i := by exact_mod_cast (by omega : 1 < c i)
    have h1 := h.toPaired.red_sum (j:=j) (g:=g) hd (by omega)
    have h2 := h.toPaired.blue_sum (g:=g) hd (by omega)
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hq)
    rw [h1,mul_left_comm _ (rate _ _ _ _),h2]
    refine le_trans (add_le_add le_rfl (sum_le_sum (fun b hb =>
      ih (rest p E b) ?_ (h.advance hb)))) ?_
    · exact ⟨sdiff_subset,fun hs =>
        (mem_sdiff.mp (hs (mem_row.mp hb).1)).2 (by simp [pair])⟩
    have ht : (l:ℝ)+unitAt j i ≤ (c i:ℝ)-1-occ g E i := by
      rw [le_sub_iff_add_le,le_sub_iff_add_le]
      exact_mod_cast (by omega : l+unitAt j i+occ g E i+1 ≤ c i)
    exact first_rate (g:=g) (E:=E) (p:=p) (f:=fun b => mass g (reduce c i) p (rest p E b))
      hl (mass_nn _ _ _ _) ht (fun _ _ =>
        ⟨mass_nn _ _ _ _,mass_mono _ _ _ sdiff_subset⟩) (h.mult i h.start)

theorem rejoin (hl : 1 ≤ l) (h : Paired p E) (hb : b ∈ E)
    (hr : Ready g c p (rest p E b) W (g b) (g (p b)) l z) :
    mass g c p E ≤ exp (rate l z (g b) (g (p b))) * mass g c p (rest p E b) := by
  rw [h.split_mass hb]
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (rate l z (g b) (g (p b))))
    (mass_nn g c p (rest p E b))
  linarith only [hh,reach hl hr]

end Schrijver.Network

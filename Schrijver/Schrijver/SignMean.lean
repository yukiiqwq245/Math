import Schrijver.Web

/-! # Averaging over independent changes of sign -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


def pm (σ : V → Bool) (x : V → ℝ) (i : V) := if σ i then x i else -x i

def switchSign (i : V) (σ : V → Bool) := Function.update σ i (!σ i)

omit [Fintype V] in
theorem switch_inv (i : V) : Function.Involutive (switchSign i) := by
  intro σ
  simp [switchSign]

omit [Fintype V] in
theorem pm_here (i : V) (x : V → ℝ) (σ : V → Bool) :
    pm (switchSign i σ) x i = -pm σ x i := by
  cases h : σ i <;> simp [pm,switchSign,h]

omit [Fintype V] in
theorem pm_other (hne : i ≠ j) (x : V → ℝ) (σ : V → Bool) :
    pm (switchSign i σ) x j = pm σ x j := by
  simp [pm,switchSign,hne.symm]

omit [Fintype V] in
theorem pm_mem (hx : x i ∈ interval) (σ : V → Bool) : pm σ x i ∈ interval := by
  unfold pm
  split
  · exact hx
  exact ⟨by linarith [hx.2],by linarith [hx.1]⟩

omit [Fintype V] in
theorem pm_sq (σ : V → Bool) (x : V → ℝ) (i : V) :
    pm σ x i ^ 2 = x i ^ 2 := by unfold pm; split <;> simp

omit [Fintype V] in
theorem pm_cos (σ : V → Bool) (x : V → ℝ) (i : V) :
    cos (pm σ x i) = cos (x i) := by unfold pm; split <;> simp

omit [Fintype V] in
theorem pm_tan (σ : V → Bool) (x : V → ℝ) (i : V) :
    tan (pm σ x i) ^ 2 = tan (x i) ^ 2 := by unfold pm; split <;> simp

def choices (V : Type) [Fintype V] : ℝ := Fintype.card (V → Bool)

theorem choices_pos (V : Type) [Fintype V] : 0 < choices V := by
  unfold choices
  exact_mod_cast Fintype.card_pos

theorem sum_switch (i : V) (f : (V → Bool) → ℝ) {C : ℝ}
    (h : ∀ σ, f σ + f (switchSign i σ) = C) :
    (∑ σ, f σ) = choices V * C / 2 := by
  have hs : ∑ σ, f (switchSign i σ) = ∑ σ, f σ := Equiv.sum_comp (switch_inv i).toPerm f
  have ht := sum_congr (s₁:=univ) rfl (fun σ _ => h σ)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,hs] at ht
  unfold choices
  linarith only [ht]

theorem sign_cross (hne : i ≠ j) (x : V → ℝ) :
    (∑ σ : V → Bool, 2 * pm σ x i * pm σ x j) = 0 := by
  have hs := sum_switch i (fun σ => 2 * pm σ x i * pm σ x j) (C:=0) (by
    intro σ
    rw [pm_here,pm_other hne]; ring)
  simpa using hs

theorem sum_sign_sq (S : Finset V) (x : V → ℝ) :
    (∑ σ : V → Bool, (∑ i ∈ S, pm σ x i)^2) = choices V * ∑ i ∈ S, (x i)^2 := by
  simp_rw [web_sq,pm_sq]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_comm (s:=univ) (t:=web S),
    sum_eq_zero (fun a ha => sign_cross (mem_web ha).2.2 x),add_zero]
  rfl

end Schrijver.Circular

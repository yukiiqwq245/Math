import Schrijver.LocalMass

/-! # Factoring the short-arc integrand against a product law -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {c : ℝ}

def trial (S : Finset V) (x : V → ℝ) := ∏ i ∈ S, cos (x i) ^ (S.card+1)

def excess (c : ℝ) (S : Finset V) (x : V → ℝ) :=
  -2 * (∑ i ∈ S, log (cos (x i))) - c * (∑ i ∈ S, x i)^2 +
    ∑ a ∈ web S, log (1+tan (x a.1)*tan (x a.2))

omit [Fintype V] in
theorem trial_pos (hx : ∀ i ∈ S, x i ∈ interval) : 0 < trial S x :=
  prod_pos fun i hi => pow_pos (cos_pos_of_mem_Ioo (hx i hi)) _

omit [Fintype V] in
theorem trial_pm (σ : V → Bool) (S : Finset V) (x : V → ℝ) : trial S (pm σ x) = trial S x := by
  simp only [trial,pm_cos]

omit [Fintype V] in
theorem log_trial (hx : ∀ i ∈ S, x i ∈ interval) :
    log (trial S x) = ((S.card:ℝ)+1) * (∑ i ∈ S, log (cos (x i))) := by
  rw [trial,Real.log_prod (fun i hi => (pow_pos (cos_pos_of_mem_Ioo (hx i hi)) _).ne'),mul_sum]
  exact sum_congr rfl (fun _ _ => by rw [Real.log_pow,Nat.cast_add,Nat.cast_one])

theorem form_log (hx : ∀ i ∈ S, x i ∈ interval) (hs : regularAngles S x) :
    log (form ⊤ S x) = ((S.card:ℝ)-1) * (∑ i ∈ S, log (cos (x i))) +
      ∑ a ∈ web S, log (1+tan (x a.1)*tan (x a.2)) := by
  have h := short_regular hx hs
  rw [complete_form,Real.log_prod (fun _ ha =>
    (short_cos h (mem_web ha).1 (mem_web ha).2.1).ne'),← web_ends,← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  obtain ⟨hi,hj,hn⟩ := mem_web ha
  have h1 := cos_pos_of_mem_Ioo (hx _ hi)
  have h2 := cos_pos_of_mem_Ioo (hx _ hj)
  rw [good_cos (hx _ hi) (hx _ hj),
    Real.log_mul (mul_pos h1 h2).ne' (small_pair (hs _ hi _ hj hn)).1.ne',
    Real.log_mul h1.ne' h2.ne']

theorem mass_trial (c : ℝ) (hx : ∀ i ∈ S, x i ∈ interval) (hs : regularAngles S x) :
    localMass ⊤ c S x = trial S x * exp (excess c S x) := by
  have h := short_regular hx hs
  rw [localMass,if_pos h]
  apply Real.log_injOn_pos (mul_pos (exp_pos _) (form_positive _ h))
    (mul_pos (trial_pos hx) (exp_pos _))
  rw [Real.log_mul (exp_pos _).ne' (form_positive _ h).ne',
    Real.log_mul (trial_pos hx).ne' (exp_pos _).ne',log_exp,log_exp,
    form_log hx hs,log_trial hx,excess]
  ring

end Schrijver.Circular

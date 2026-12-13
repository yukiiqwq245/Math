import Schrijver.GraphValues
import Schrijver.Uniform

/-! # Real-variable consequences of the finite certificate -/
noncomputable section
namespace Schrijver.Scalar
open Real
open _root_.Schrijver.Bound

/-- The inequalities after rounding, before the two logarithmic
comparisons at the full vertex. The ambient graph count appears in
`bar` through `logProb`. -/
structure Tests (d : ℕ) : Prop where
  pos : 0 < beta d
  fall : beta d + smallR d < beta (d-2) + smallR (d-2)
  open_full : -2 * (log (π/2)/2) - log (Scalar.h d:ℝ) < ((d:ℝ)-1)*beta (d-2)
  diff : 3/2 * (d*alpha d) < (d:ℝ)^2 * gap d
  second : 7/12 < (d:ℝ)*(beta (d-2) + 1/2*gap d - smallR d - 1/2*alpha d)
  third : 4/9 < (d:ℝ)*(beta (d-2) + gap d - alpha d)
  potential_gap : log (d:ℝ) - 153/100 < (d:ℝ)^2/2 * (potential (d-2) - potential d)
  order : smallR d < alpha d
  scale : 1/(9*((d:ℝ)-1)) < alpha d
  pair : 2*alpha d + beta d - smallR d < 23/80
  mix : 2*(alpha d + beta d - smallR d) < 23/80 + 4/(9*((d:ℝ)-1))
  endpt : 7/12 < (d:ℝ)*beta d - d*alpha d + d*smallR d
  correlation : 2*potential d < d*beta d

theorem prev_even {d : ℕ} (hd : 4 ≤ d) (he : Even d) : 2 ≤ d-2 ∧ Even (d-2) := by
  obtain ⟨k,hk⟩ := he
  exact ⟨by omega, k-1,by omega⟩

theorem finite_tests {d : ℕ} (hd : 4 ≤ d ∧ d ≤ 18 ∧ Even d) : Tests d := by
  have ha : 2 ≤ d ∧ Even d := ⟨by omega,hd.2.2⟩
  have hp := prev_even hd.1 hd.2.2
  have hh := checked hd
  simp only [checks,testValue,delta,minus,plus,times,exactQ,logQ,C,X,
    alpha_cell ha,beta_cell ha,beta_cell hp,r_cell ha.1,r_cell hp.1,
    a_cell ha,b_cell ha,P_eq ha,P_eq hp] at hh
  push_cast at hh
  obtain ⟨a,b,c,e,f,g,i,j,k,l,m,n,p⟩ := hh
  exact ⟨a,b,c,e,f,g,i,j,k,l,m,n,p⟩

theorem Tests.pairs {d : ℕ} (h : Tests d) (hd : 4 ≤ d) :
    max (alpha d + beta d) (2*alpha d + beta d - smallR d) < log (4/3) ∧
    alpha d + 2*(beta d - smallR d) < log (2/(1+(z d:ℝ))) ∧
    2*(alpha d + beta d - smallR d) < -log (Deletion.mixture (1/((d:ℝ)-1))) := by
  have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hu : 0 < (d:ℝ) - 1 := by linarith
  have hz : (z d:ℝ) = (1-1/((d:ℝ)-1))/2 := by
    unfold z
    push_cast
    field_simp
    ring
  rw [hz]
  refine Deletion.pairTests (by positivity) ?_ h.order.le ?_ h.pair.le ?_
  · rw [div_le_iff₀ hu]; linarith
  · rw [show (1:ℝ)/((d:ℝ)-1)/9 = 1/(9*((d:ℝ)-1)) by field_simp]
    exact h.scale.le
  · rw [show 4*(1/((d:ℝ)-1))/9 = 4/(9*((d:ℝ)-1)) by field_simp]
    exact h.mix.le

theorem Tests.endpoint {d : ℕ} (h : Tests d) (hd : 4 ≤ d) (he : Even d) :
    -log (Scalar.h d:ℝ) - log (M d) - log (2*((d:ℝ)-1)/d)/2 + d*smallR d >
      2*alpha d + d*beta d := by
  have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hu : 0 < (d:ℝ) - 1 := by linarith
  have hv := Deletion.endpoint (d:=(d:ℝ)) (L:=bar d) (h:=log (Scalar.h d:ℝ))
    (a:=alpha d) (b:=beta d) (by linarith) rfl rfl rfl h.endpt (mixed_bound hd he)
  have hi : bar d - log (Scalar.h d:ℝ) - beta d + smallR d*((d:ℝ)-1) =
      log (2*((d:ℝ)-1)/d)/2 := by
    rw [smallR,div_mul_cancel₀ _ hu.ne',beta,potential]
    ring
  rw [hi] at hv
  linarith only [hv]

theorem at_two :
    alpha 2 = 0 ∧ smallR 2 = 0 ∧ beta 2 = log 2/3 ∧ potential 2 = log 2/3 := by
  have hg : prod 2 = 1 := by decide +kernel
  have hh : h 2 = 1/2 := by decide +kernel
  have hl : bar 2 = -(2*log 2)/3 := by
    change log ((tournament 3:ℝ)/2^3)/((2:ℕ)+1:ℝ) = _
    rw [Score.tournament3]
    push_cast
    rw [log_div (by norm_num) (by norm_num), log_pow]
    push_cast
    ring
  have hp : potential 2 = log 2/3 := by
    rw [potential,hh,hl]
    push_cast
    rw [one_div,log_inv]
    ring
  have ht : openSum 2 = 0 := by simp [openSum,hg]
  simp only [alpha,beta,smallR,hp,ht,hl]
  norm_num
  ring

theorem Tests.nonneg {d : ℕ} (h : Tests d) (hd : 4 ≤ d) :
    0 < alpha d ∧ 0 < gap d := by
  have hl : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ)-1 := by linarith
  have h1 := lt_trans (by positivity) h.scale
  exact ⟨h1,pos_of_mul_pos_right (lt_trans (by positivity) h.diff) (sq_nonneg _)⟩

end Schrijver.Scalar

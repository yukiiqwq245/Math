import Schrijver.Tournaments
import Schrijver.Endpoint

/-! # Identifying the finite input with Schrijver's graph count

All numbers in the finite A-column now refer to the actual
Eulerian orientation count on the complete graph.
-/
namespace Schrijver.Scalar
open Score Real _root_.Schrijver.Bound
noncomputable section

theorem low_count {d : ℕ} (h : 2 ≤ d ∧ d ≤ 12 ∧ Even d) :
    counts d = tournament (d+1) := by
  obtain ⟨_,_,k,hk⟩ := h
  have : d = 2 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 10 ∨ d = 12 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  · exact tournament3.symm
  · exact tournament5.symm
  · exact tournament7.symm
  · exact tournament9.symm
  · exact tournament11.symm
  · exact tournament13.symm

def logProb (d : ℕ) : ℝ :=
  log ((tournament (d+1) : ℝ)/2^(d/2*(d+1))) / (d+1:ℝ)

def bar (d : ℕ) : ℝ :=
  let m := (d:ℝ)+1
  if d ≤ 12 then logProb d else
    (log m + log (π/2)/2 - 1/2)/m + 1/(8*m^2) - log (π/2)/2 - log m/2

def potential (d : ℕ) : ℝ := bar d - log (h d : ℝ)
def openSum (d : ℕ) : ℝ := - log (prod d : ℝ) / 2
def beta (d : ℕ) : ℝ := potential d - openSum d / d
def alpha (d : ℕ) : ℝ := - bar d - d * beta d
def smallR (d : ℕ) : ℝ := (log (2*((d:ℝ)-1)/d)/2 - openSum d / d) / ((d:ℝ)-1)
def gap (d : ℕ) : ℝ := beta (d-2) - beta d

theorem bar_eq {d : ℕ} (h : 2 ≤ d ∧ Even d) : (L d (counts d)).val = bar d := by
  unfold L bar
  dsimp only
  split
  next hd =>
    rw [low_count ⟨h.1,hd,h.2⟩]
    simp only [times,logQ,logProb,prob]
    push_cast
    ring
  next =>
    simp only [times,plus,minus,exactQ,logQ,C]
    push_cast
    ring

theorem T_eq (d : ℕ) : (T d).val = openSum d := by
  simp only [T,times,logQ,openSum]
  push_cast
  ring

theorem P_eq {d : ℕ} (h : 2 ≤ d ∧ Even d) : (PP d).val = potential d := by
  simp only [PP,P,minus,logQ,potential,bar_eq h]

theorem beta_eq {d : ℕ} (h : 2 ≤ d ∧ Even d) : (b d (counts d)).val = beta d := by
  change (PP d).val - (↑((1:ℚ)/d) : ℝ)*(T d).val = _
  rw [P_eq h,T_eq,beta]
  push_cast
  ring

theorem beta_cell {d : ℕ} (h : 2 ≤ d ∧ Even d) : (bb d).val = beta d :=
  (bb_eq (by omega)).trans (beta_eq h)

theorem alpha_eq {d : ℕ} (h : 2 ≤ d ∧ Even d) : (a d (counts d)).val = alpha d := by
  simp only [a,minus,times,bar_eq h,beta_eq h,alpha]
  push_cast
  ring

theorem alpha_cell {d : ℕ} (h : 2 ≤ d ∧ Even d) : (aa d).val = alpha d :=
  (aa_eq (by omega)).trans (alpha_eq h)

theorem a_cell {d : ℕ} (h : 2 ≤ d ∧ Even d) : (aCell d).val = d*alpha d := by
  change (↑(d:ℚ):ℝ) * (a d (counts d)).val = _
  rw [alpha_eq h]
  push_cast
  rfl

theorem b_cell {d : ℕ} (h : 2 ≤ d ∧ Even d) : (BB d).val = d*beta d := by
  rw [BB_eq (by omega : 0 < d)]
  change (↑(d:ℚ):ℝ) * (b d (counts d)).val = _
  rw [beta_eq h]
  push_cast
  rfl

theorem r_cell {d : ℕ} (h : 2 ≤ d) : (rr d).val = smallR d := by
  rw [rr_eq (by omega : 0 < d)]
  simp only [r,times,minus,G,logQ,smallR,T_eq]
  push_cast
  ring

theorem finite_table {d : ℕ} (h : 4 ≤ d ∧ d ≤ 18 ∧ Even d) :
    |1000 * (d*alpha d) - printed d| ≤ 1/2 := by
  rw [← a_cell ⟨by omega,h.2.2⟩]
  exact table h

end
end Schrijver.Scalar

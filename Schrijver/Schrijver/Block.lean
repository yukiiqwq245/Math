import Schrijver.Tests

/-! # Small degrees in the equal-neighbourhood case
The five lower margins use a common 1/100. Section 14 starts at 18,
but both boundary rows 16 and 18 are checked here.
-/
namespace Schrijver.Scalar
noncomputable section
open Real
open _root_.Schrijver.Bound

def harmonic (n : ℕ) : ℚ :=
  ((List.range n).map fun i : ℕ => 1/((i:ℚ)+1)).sum

def adjust (d j : ℕ) : ℚ :=
  let l := d+1-j
  (d:ℚ)^2*((l:ℚ) - harmonic l)/(2*(d-1:ℚ)^2*(d-3:ℚ))

def phi (d j : ℕ) : ℝ := log d - 153/100 + adjust d j

def trial (d : ℕ) : ℕ := max 5 (d/3+1)

abbrev margins (d : ℕ) : Prop :=
  let j := trial d
  separated (aCell d +ᵇ exactQ (1/100))
    ((2*(j:ℚ)/d) •ᵇ (X d -ᵇ exactQ (153/100) +ᵇ exactQ (adjust d j)))

abbrev edgeTests (d : ℕ) : Prop :=
  separated (exactQ (1/4)) (halfX d -ᵇ aCell d) ∧
  separated (halfX d -ᵇ aCell d) (exactQ (1/3)) ∧
  separated (lowerB d) (BB d) ∧ separated (BB d) (upperB d) ∧
  separated (aa d) (exactQ (7/100)) ∧ separated ((6:ℚ) •ᵇ bb d) (exactQ (57/100))

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
theorem margin10 : margins 10 := by decide +kernel
theorem margin12 : margins 12 := by decide +kernel
theorem margin14 : margins 14 := by decide +kernel
theorem margin16 : margins 16 := by decide +kernel
theorem margin18 : margins 18 := by decide +kernel
theorem edge16 : edgeTests 16 := by decide +kernel
theorem edge18 : edgeTests 18 := by decide +kernel

theorem five {d : ℕ} (hd : 10 ≤ d ∧ d ≤ 18 ∧ Even d) :
    d*alpha d + 1/100 < (2*(trial d:ℝ)/d)*phi d (trial d) := by
  have h : margins d := by
    obtain ⟨_,_,k,hk⟩ := hd
    have : d = 10 ∨ d = 12 ∨ d = 14 ∨ d = 16 ∨ d = 18 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact margin10
    · exact margin12
    · exact margin14
    · exact margin16
    · exact margin18
  have hu := Bound.lt h
  have ha : 2 ≤ d ∧ Even d := ⟨by omega,hd.2.2⟩
  simp only [plus, minus, times, exactQ, X, logQ, a_cell ha] at hu
  push_cast at hu
  exact hu

theorem no_five {d : ℕ} (hd : 4 ≤ d ∧ d ≤ 8 ∧ Even d) :
    alpha d < 5 * gap d := by
  have h : separated (aa d) ((5:ℚ) •ᵇ delta d) := by
    obtain ⟨_,_,k,hk⟩ := hd
    have : d = 4 ∨ d = 6 ∨ d = 8 := by omega
    rcases this with rfl|rfl|rfl <;> decide +kernel
  have hu := Bound.lt h
  have ha : 2 ≤ d ∧ Even d := ⟨by omega,hd.2.2⟩
  simp only [alpha_cell ha, delta, times, minus, beta_cell ha, beta_cell (prev_even hd.1 hd.2.2)] at hu
  push_cast at hu
  exact hu

structure Profile (d : ℕ) : Prop where
  AV : 1/4 < log d/2 - d*alpha d
  VA : log d/2 - d*alpha d < 1/3
  lower : log d/2+log (π/2)/2-(3*log d-2)/(2*d) < d*beta d
  upper : d*beta d < log d/2 + log (π/2)/2

theorem boundary {d : ℕ} (hd : d = 16 ∨ d = 18) :
    Profile d ∧ alpha d < 7/100 ∧ 6*beta d < 57/100 := by
  have ha : 2 ≤ d ∧ Even d := by rcases hd with rfl|rfl <;> decide
  have h : edgeTests d := by rcases hd with rfl|rfl; exact edge16; exact edge18
  obtain ⟨a,b,c,e,f,g⟩ := h
  have ru := And.intro (Bound.lt a) (And.intro (Bound.lt b) (And.intro (Bound.lt c)
    (And.intro (Bound.lt e) (And.intro (Bound.lt f) (Bound.lt g)))))
  simp only [lowerB,upperB,halfX,X,logQ,C,times,minus,plus,exactQ,alpha_cell ha,beta_cell ha,
    a_cell ha,b_cell ha] at ru
  push_cast at ru
  obtain ⟨a1,a2,b1,b2,f1,g1⟩ := ru
  refine ⟨⟨by linarith only [a1],by linarith only [a2],?_,by linarith only [b2]⟩,f1,g1⟩
  rw [div_eq_mul_one_div (3*log (d:ℝ)-2)]
  linarith only [b1]

end
end Schrijver.Scalar

import Schrijver.Bounds

/-! Exact scalar quantities of Sections 4, 13 and 14.
The number of regular tournaments is an explicit argument in the low-degree branch. -/
namespace Schrijver.Scalar

/-- Central binomial probability at an even integer. -/
def h (d : ℕ) : ℚ := (Nat.choose d (d/2) : ℚ) / (2^d)
def z (d : ℕ) : ℚ := ((d:ℚ)-2)/(2*(d-1:ℚ))
def g (d j : ℕ) : ℚ := (j:ℚ)*(j-1)/(((d:ℚ)-1)^2*(d+1-j:ℚ))
def prod (d : ℕ) : ℚ := ((List.range d).map fun j => 1 - g d j).prod

/-- Coefficient formula of Section 4, evaluated at z_*. -/
def I (d : ℕ) : ℚ :=
  ((List.range (d/2+1)).map fun j => h (2*j) * h (d-2*j) * z d ^ j).sum / h d

def prob (d N : ℕ) : ℚ := (N:ℚ) / (2^(d/2*(d+1)))

noncomputable section
open _root_.Schrijver.Bound
infixl:65 " +ᵇ " => Bound.plus
infixl:65 " -ᵇ " => Bound.minus
infixr:70 " •ᵇ " => Bound.times

def L (d N : ℕ) : Bound :=
  let m := (d:ℚ)+1
  if d ≤ 12 then (1/m) •ᵇ logQ (prob d N) else
    (1/m) •ᵇ (logQ m +ᵇ C -ᵇ exactQ (1/2)) +ᵇ exactQ (1/(8*m^2))
    -ᵇ C -ᵇ (1/2) •ᵇ logQ m

def P (d N : ℕ) := L d N -ᵇ logQ (h d)
def T (d : ℕ) := (-1/2) •ᵇ logQ (prod d)
def b (d N : ℕ) := P d N -ᵇ (1/(d:ℚ)) •ᵇ T d
def a (d N : ℕ) := (-1) •ᵇ L d N -ᵇ (d:ℚ) •ᵇ b d N
def A (d N : ℕ) := (d:ℚ) •ᵇ a d N
def B (d N : ℕ) := (d:ℚ) •ᵇ b d N
def G (d : ℕ) := (1/2) •ᵇ logQ (2*((d:ℚ)-1)/d)
def r (d : ℕ) := (1/((d:ℚ)-1)) •ᵇ (G d -ᵇ (1/(d:ℚ)) •ᵇ T d)

def X (d : ℕ) := logQ d
def halfX (d : ℕ) := (1/2) •ᵇ X d
def V (d N : ℕ) := halfX d -ᵇ A d N
def lowerB (d : ℕ) := halfX d +ᵇ C -ᵇ (1/(2*(d:ℚ))) •ᵇ
  ((3:ℚ) •ᵇ X d -ᵇ exactQ 2)
def upperB (d : ℕ) := halfX d +ᵇ C

end
end Schrijver.Scalar

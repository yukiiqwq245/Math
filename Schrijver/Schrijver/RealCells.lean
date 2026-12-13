import Schrijver.Precise
import Schrijver.ShortTable

/-! # Enclosures using the exact tournament count -/
noncomputable section
namespace Schrijver.Scalar
open Real Finset
open scoped Classical

open _root_.Schrijver.Bound Loop

variable {d a N M t : ℕ}

def trueCell (d N : ℕ) : Bound :=
  (1/((d:ℚ)+1)) •ᵇ logQ (prob d N)

def excessCell (d N : ℕ) := trueCell d N -ᵇ L d (counts d)

def fullCell (d N : ℕ) := trueCell d N -ᵇ logQ (h d)

theorem true_val (hc : N = tournament (d+1)) :
    (trueCell d N).val = logProb d := by
  simp only [trueCell,times,logQ,prob,logProb,hc]
  push_cast
  ring

theorem full_val (he : Even d) (hc : N = tournament (d+1)) :
    (fullCell d N).val = price d := by
  simp only [fullCell,minus,logQ,true_val hc,price,Profile.h_val he]

theorem excess_val (hd : 2 ≤ d) (he : Even d) (hc : N = tournament (d+1)) :
    (excessCell d N).val = surplus d := by
  simp only [excessCell,minus,true_val hc,bar_eq ⟨hd,he⟩,surplus,price,potential,Profile.h_val he]
  ring

theorem enough_of_excess (he : Even d) (h : 0 ≤ surplus d) : Enough d := by
  rw [surplus,price,potential,Profile.h_val he] at h
  unfold Enough
  linarith only [h]

def lossCell (d N : ℕ) :=
  aa d -ᵇ ((d:ℚ)+1) •ᵇ excessCell d N

theorem loss_val (hd : 2 ≤ d) (he : Even d) (hc : N = tournament (d+1)) :
    (lossCell d N).val = loss d := by
  simp only [lossCell,minus,times,loss,alpha_cell ⟨hd,he⟩,excess_val hd he hc]
  push_cast
  rfl

def thetaCell (d t N : ℕ) : Bound :=
  fullCell d N -ᵇ ((-1/2:ℚ)/((↑(d-t:ℕ):ℚ)+1)) •ᵇ logQ (partProd d (d-t+1))

theorem theta_val (hd : 1 ≤ d) (he : Even d) (ht : 1 ≤ t) (hc : N = tournament (d+1)) :
    (thetaCell d t N).val = recovered d t + surplus d := by
  simp only [thetaCell,minus,times,logQ,full_val he hc,recovered,surplus,
    left_open d hd ht,Open.pot]
  push_cast
  have hu := part_sum (D:=d-1) (j:=d-t) (by omega)
  rw [Nat.sub_add_cancel hd] at hu
  rw [← hu]
  ring

def coefQ (d t a : ℕ) : ℚ :=
  ((d:ℚ)-a)/(2*((d:ℚ)-1)^2*((a:ℚ)-1)) * (t-harmonic t)

def adjustedCell (d t a N M : ℕ) : Bound :=
  thetaCell a t M -ᵇ thetaCell d t N +ᵇ exactQ (coefQ d t a)

theorem adjusted_val (hd : 1 ≤ d) (he : Even d) (ht : 1 ≤ t) (hc : N = tournament (d+1))
    (ha : 1 ≤ a) (he' : Even a) (hc' : M = tournament (a+1)) :
    (adjustedCell d t a N M).val = adjusted d t a := by
  simp only [adjustedCell,plus,minus,exactQ,theta_val hd he ht hc,theta_val ha he' ht hc',
    coefQ,adjusted,Q,corr,savings_harmonic]
  push_cast
  ring

end Schrijver.Scalar

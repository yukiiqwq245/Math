import Schrijver.Margins
import Schrijver.Price14

/-! # Uniform stopping times in degrees sixteen and eighteen -/
noncomputable section
namespace Schrijver.Scalar
open Real Finset
open scoped Classical

open _root_.Schrijver.Bound Loop


def N17 : ℕ := 855847205541481495117975879680
def N19 : ℕ := 427102683126284520201657800159366676480

theorem tab14 : listed 14 N15 := ⟨by decide,by decide,count15⟩

variable {x : ℕ}
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem grade16 (hx : listed 16 N17) :
    Enough 16 ∧ 0 < loss 16 ∧ price 16 < price 14 :=
  dec_val hx tab14 (by decide +kernel)

theorem grade18 (hx : listed 18 N19) (hy : listed 16 N17) :
    Enough 18 ∧ 0 < loss 18 ∧ price 18 < price 16 :=
  dec_val hx hy (by decide +kernel)

theorem d16k5 (hx : listed 16 N17)
    (lo : 7 ≤ x) (hi : x ≤ 14) (he : Even x) :
    loss 16 + 1/500 < 5*improved 16 7 x := by
  obtain ⟨j,hj⟩ := he
  have hh : x = 8 ∨ x = 10 ∨ x = 12 ∨ x = 14 := by omega
  rcases hh with rfl|rfl|rfl|rfl
  · have h := clear_val (r:=1/500) (k:=5) hx (low_listed (d:=8) (by decide)) (by decide : 1 ≤ 7)
      (by decide +kernel)
    push_cast at h
    exact h
  · have h := clear_val (r:=1/500) (k:=5) hx (low_listed (d:=10) (by decide)) (by decide : 1 ≤ 7)
      (by decide +kernel)
    push_cast at h
    exact h
  · have h := clear_val (r:=1/500) (k:=5) hx (low_listed (d:=12) (by decide)) (by decide : 1 ≤ 7)
      (by decide +kernel)
    push_cast at h
    exact h
  · have h := clear_val (r:=1/500) (k:=5) hx tab14 (by decide : 1 ≤ 7)
      (by decide +kernel)
    push_cast at h
    exact h

theorem d18k6 (hx : listed 18 N19) (hy : listed 16 N17)
    (lo : 7 ≤ x) (hi : x ≤ 16) (he : Even x) :
    loss 18 + 1/200 < 6*improved 18 7 x := by
  obtain ⟨j,hj⟩ := he
  have hh : x = 8 ∨ x = 10 ∨ x = 12 ∨ x = 14 ∨ x = 16 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl
  · have h := clear_val (r:=1/200) (k:=6) hx (low_listed (d:=8) (by decide)) (by decide : 1 ≤ 7)
      (by decide +kernel)
    push_cast at h
    exact h
  · have h := clear_val (r:=1/200) (k:=6) hx (low_listed (d:=10) (by decide)) (by decide : 1 ≤ 7)
      (by decide +kernel)
    push_cast at h
    exact h
  · have h := clear_val (r:=1/200) (k:=6) hx (low_listed (d:=12) (by decide)) (by decide : 1 ≤ 7)
      (by decide +kernel)
    push_cast at h
    exact h
  · have h := clear_val (r:=1/200) (k:=6) hx tab14 (by decide : 1 ≤ 7)
      (by decide +kernel)
    push_cast at h
    exact h
  · have h := clear_val (r:=1/200) (k:=6) hx hy (by decide : 1 ≤ 7)
      (by decide +kernel)
    push_cast at h
    exact h

theorem d18k5 (hx : listed 18 N19) (hy : listed 16 N17)
    (lo : 13 ≤ x) (hi : x ≤ 16) (he : Even x) :
    loss 18 + 1/5000 < 5*improved 18 14 x := by
  obtain ⟨j,hj⟩ := he
  have hh : x = 14 ∨ x = 16 := by omega
  rcases hh with rfl|rfl
  · have h := clear_val (r:=1/5000) (k:=5) hx tab14 (by decide : 1 ≤ 14)
      (by decide +kernel)
    push_cast at h
    exact h
  · have h := clear_val (r:=1/5000) (k:=5) hx hy (by decide : 1 ≤ 14)
      (by decide +kernel)
    push_cast at h
    exact h

end Schrijver.Scalar

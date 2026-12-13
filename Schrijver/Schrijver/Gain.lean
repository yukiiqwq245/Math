import Schrijver.Terminals
import Schrijver.Universal
import Schrijver.Normalization

/-! # What each vertex and each incident edge contribute -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar

def term (p : ℕ → ℝ) (d n : ℕ) : ℝ :=
  if n = d then p d else Open.pot (↑(d-1:ℕ)) n

def charge (d s : ℕ) :=
  if s = d then beta d else Open.step (↑(d-1:ℕ)) s

theorem charge_le {p : ℕ → ℝ} {s d : ℕ} (hp : potential d ≤ p d) (hs : 1 ≤ s) (hd : s ≤ d) :
    charge d s ≤ term p d s-term p d (s-1) := by
  rw [term,term,charge,if_neg (by omega : s-1 ≠ d)]
  by_cases hh : s = d
  · subst s
    obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    simp only [if_true,Nat.succ_eq_add_one,Nat.add_sub_cancel]
    linarith only [beta_pot D,hp]
  · simp [hh,Open.step]

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i : V}

def Above (G : SimpleGraph V) (p : ℕ → ℝ) := ∀ i, potential (deg G i) ≤ p (deg G i)
def Full (G : SimpleGraph V) (S : Finset V) (i : V) := size G S i = deg G i
def coeff (G : SimpleGraph V) (S : Finset V) (i : V) := charge (deg G i) (size G S i)
def budget (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) :=
  ∑ i ∈ S, term p (deg G i) (size G S i)
def slack (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) :=
  budget G p S - log (F G S)
def gain (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) (v : V) :=
  slack G p S - slack G p (S.erase v)
def cost (G : SimpleGraph V) (S : Finset V) (v : V) :=
  log (F G S) - log (F G (S.erase v))

theorem proxy_above (G : SimpleGraph V) : Above G potential := fun _ => le_rfl

theorem size_pos (h : i ∈ near G S v) : 0 < size G S i :=
  card_pos.mpr ⟨v,near_sym.mp h⟩

theorem size_drop (h : i ∈ near G S v) : size G (S.erase v) i = size G S i-1 := by
  rw [size,size,near_erase h,card_erase_of_mem (near_sym.mp h)]

theorem size_same (hi : i ≠ v) (h : i ∉ near G S v) :
    size G (S.erase v) i = size G S i := by
  have hh : near G (S.erase v) i = near G S i := by
    ext j
    by_cases hj : j = v
    · subst j
      exact iff_of_false (fun x => (mem_erase.mp (mem_near.mp x).2.1).1 rfl) (mt near_sym.mp h)
    · simp [hi,hj]
  rw [size,hh]; rfl

theorem term_lb (hp : Above G p) (S : Finset V) (v : V) :
    term potential (deg G v) (size G S v) ≤ term p (deg G v) (size G S v) := by
  unfold term
  split
  · exact hp v
  · exact le_rfl

theorem erase_sub (G : SimpleGraph V) (S : Finset V) (v : V) :
    near G S v ⊆ S.erase v := by
  intro i hi
  obtain ⟨_,h,e⟩ := mem_near.mp hi
  exact mem_erase.mpr ⟨e.ne',h⟩

theorem reduction (hp : Above G p) (hv : v ∈ S) :
    term potential (deg G v) (size G S v) + ∑ i ∈ near G S v, coeff G S i ≤
      budget G p S - budget G p (S.erase v) := by
  let f := fun i => term p (deg G i) (size G S i)-term p (deg G i) (size G (S.erase v) i)
  have hs : (∑ i ∈ near G S v, coeff G S i) ≤ ∑ i ∈ S.erase v, f i := by
    rw [← sum_subset (erase_sub G S v) (f:=f) (by
      intro i hi hn
      simp only [f,size_same (mem_erase.mp hi).1 hn,sub_self])]
    apply sum_le_sum
    intro i hi
    rw [coeff]
    dsimp only [f]
    rw [size_drop hi]
    exact charge_le (hp _) (size_pos hi) (size_le _ _ _)
  dsimp only [f] at hs
  rw [sum_sub_distrib] at hs
  rw [budget,budget,← add_sum_erase _ _ hv]
  linarith only [hs,term_lb hp S v]

theorem gain_lb (hp : Above G p) (hv : v ∈ S) :
    term potential (deg G v) (size G S v) + (∑ i ∈ near G S v, coeff G S i) - cost G S v ≤
      gain G p S v := by
  rw [gain,slack,slack,cost]
  linarith only [reduction hp hv]

end Schrijver.Loop

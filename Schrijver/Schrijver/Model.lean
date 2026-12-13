import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Schrijver's Eulerian orientation conjecture for finite simple graphs

An orientation stores the set of out-neighbours at each vertex. The first axiom
gives coverage and rules out non-edges. The second gives exclusivity.
-/
noncomputable section
open Finset
open scoped Classical
namespace Schrijver

variable {V W : Type} [Fintype V] [Fintype W]
def nbr (G : SimpleGraph V) (v : V) : Finset V := univ.filter (G.Adj v)
def deg (G : SimpleGraph V) (v : V) : ℕ := (nbr G v).card

@[simp] theorem mem_nbr {G : SimpleGraph V} {v w : V} : w ∈ nbr G v ↔ G.Adj v w := by
  simp [nbr]

theorem deg_eq_degree (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    deg G v = G.degree v := by
  have h : nbr G v = G.neighborFinset v := by ext; simp
  rw [deg, h, G.card_neighborFinset_eq_degree]

structure Directs (G : SimpleGraph V) (p : V → Finset V) : Prop where
  cover : ∀ v w, G.Adj v w ↔ w ∈ p v ∨ v ∈ p w
  disjoint : ∀ v w, w ∈ p v → v ∉ p w

abbrev Orientation (G : SimpleGraph V) := {p : V → Finset V // Directs G p}

def Balanced (G : SimpleGraph V) (p : V → Finset V) : Prop :=
  ∀ v, 2 * (p v).card = deg G v

abbrev EO (G : SimpleGraph V) := {p : V → Finset V // Directs G p ∧ Balanced G p}

/-- The unweighted count of Eulerian orientations. -/
def epsilon (G : SimpleGraph V) : ℕ := Nat.card (EO G)

theorem epsilon_card (G : SimpleGraph V) [Fintype (EO G)] : epsilon G = Fintype.card (EO G) :=
  Nat.card_eq_fintype_card

def K (n : ℕ) : SimpleGraph (Fin n) := ⊤
def tournament (n : ℕ) : ℕ := epsilon (K n)

def factor (d : ℕ) : ℝ := (tournament (d+1) : ℝ) ^ (((d:ℝ) + 1)⁻¹)

def target (G : SimpleGraph V) : ℝ := ∏ v, factor (deg G v)

def EvenDegrees (G : SimpleGraph V) : Prop := ∀ v, Even (deg G v)
def CliqueComponents (G : SimpleGraph V) : Prop :=
  ∀ i j, G.Reachable i j → i ≠ j → G.Adj i j

/-- Conjecture B. This definition does not assume the claim. -/
def ConjectureB : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    EvenDegrees G → (epsilon G : ℝ) ≤ target G

/-- The strengthened statement, including the proposed equality criterion. -/
def Sharp (G : SimpleGraph V) : Prop :=
  (epsilon G : ℝ) ≤ target G ∧ ((epsilon G : ℝ) = target G ↔ CliqueComponents G)

theorem factor_nonneg (d : ℕ) : 0 ≤ factor d := by
  unfold factor
  positivity

theorem factor_pow (d : ℕ) : factor d ^ (d+1) = (tournament (d+1) : ℝ) := by
  unfold factor
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  push_cast
  rw [inv_mul_cancel₀ (by positivity), Real.rpow_one]

theorem target_nonneg (G : SimpleGraph V) : 0 ≤ target G :=
  prod_nonneg fun _ _ => factor_nonneg _

variable {G : SimpleGraph V} {p : V → Finset V} {i j : V}

omit [Fintype V] in
theorem Directs.adj (h : Directs G p) (hx : j ∈ p i) : G.Adj i j :=
  (h.cover i j).2 (Or.inl hx)

omit [Fintype V] in
theorem Directs.reverse (h : Directs G p) (e : G.Adj i j) :
    j ∈ p i ↔ i ∉ p j :=
  ⟨h.disjoint i j, fun h0 => ((h.cover i j).1 e).resolve_right h0⟩

theorem Directs.sub (h : Directs G p) (i : V) : p i ⊆ nbr G i :=
  fun _ hj => mem_nbr.mpr (h.adj hj)

theorem eo_even (u : EO G) : EvenDegrees G :=
  fun v => ⟨(u.val v).card, by rw [← u.property.2 v, two_mul]⟩

theorem eps_zero_of_odd (h : ¬ EvenDegrees G) : epsilon G = 0 := by
  have : IsEmpty (EO G) := ⟨fun u => h (eo_even u)⟩
  rw [epsilon_card, Fintype.card_eq_zero]


theorem deg_complete (v : V) : deg (⊤ : SimpleGraph V) v = Fintype.card V - 1 := by
  have h : nbr (⊤ : SimpleGraph V) v = univ.erase v := by
    ext w
    simp [SimpleGraph.top_adj, ne_comm]
  simp [deg, h]

@[simp] theorem deg_K {n : ℕ} (v : Fin n) : deg (K n) v = n-1 := by
  simp [K, deg_complete]

theorem deg_lt (G : SimpleGraph V) (v : V) : deg G v < Fintype.card V := by
  rw [deg_eq_degree]
  exact G.degree_lt_card_verts v

theorem pos_of_adj {i j : V} (e : G.Adj i j) : 0 < deg G i :=
  card_pos.mpr ⟨j, mem_nbr.mpr e⟩

theorem adj_all_of_deg (i : V) (hd : deg G i + 1 = Fintype.card V) (j : V) (h : i ≠ j) :
    G.Adj i j := by
  have he : nbr G i = univ.erase i := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨(mem_nbr.mp hx).ne',mem_univ _⟩
    · rw [card_erase_of_mem (mem_univ i),card_univ, ← hd]
      exact le_rfl
  exact mem_nbr.mp (he.symm ▸ mem_erase.mpr ⟨h.symm,mem_univ _⟩)

theorem complete_of_deg (hd : ∀ i, deg G i + 1 = Fintype.card V) : G = ⊤ := by
  ext i j
  rw [SimpleGraph.top_adj]
  exact ⟨fun h => h.ne, adj_all_of_deg i (hd i) j⟩

end Schrijver

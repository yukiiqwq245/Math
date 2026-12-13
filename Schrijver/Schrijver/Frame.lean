import Schrijver.Complement
import Schrijver.TriCycles

/-! # A triangle in the complement -/
noncomputable section
namespace Schrijver.Triangle
open Real Finset
open scoped Classical

variable {V : Type} [Fintype V] {a b c i j : V} {d : ℕ}

variable {H : SimpleGraph V}

def Missing (H : SimpleGraph V) (W : Finset V) : Prop :=
  ∀ i j, Hᶜ.Adj i j ↔ i ≠ j ∧ i ∈ W ∧ j ∈ W

def arrows (a b c i : V) : Finset V :=
  univ.filter fun j => (i=a ∧ j=b) ∨ (i=b ∧ j=c) ∨ (i=c ∧ j=a)

@[simp] theorem mem_arrows : j ∈ arrows a b c i ↔
    (i=a ∧ j=b) ∨ (i=b ∧ j=c) ∨ (i=c ∧ j=a) := by simp [arrows]

theorem tri_degree (h : Missing H {a,b,c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (i : V) : deg Hᶜ i = if i ∈ ({a,b,c} : Finset V) then 2 else 0 := by
  have hs : ({a,b,c} : Finset V).card = 3 := by
    simp [hab,hac,hbc]
  by_cases hi : i ∈ ({a,b,c} : Finset V)
  · have hn : nbr Hᶜ i = ({a,b,c} : Finset V).erase i := by
      ext j
      rw [mem_nbr,h,mem_erase]
      exact ⟨fun e => ⟨e.1.symm,e.2.2⟩,fun e => ⟨e.1.symm,hi,e.2⟩⟩
    rw [deg,hn,card_erase_of_mem hi,hs,if_pos hi]
  · have hn : nbr Hᶜ i = ∅ := eq_empty_of_forall_notMem fun j hj =>
      hi (((h i j).mp (mem_nbr.mp hj)).2.1)
    rw [deg,hn,card_empty,if_neg hi]

def directedTriangle (h : Missing H {a,b,c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    EO Hᶜ := by
  refine ⟨arrows a b c,⟨?_,?_⟩,?_⟩
  · intro i j
    simp only [h i j,mem_arrows,mem_insert,mem_singleton]
    grind
  · intro i j
    simp only [mem_arrows]
    grind
  · intro i
    rw [tri_degree h hab hac hbc]
    by_cases ha : i = a
    · subst i
      have hh : arrows a b c a = {b} := by ext; simp [hab,hac]
      simp [hh]
    by_cases hb : i = b
    · subst i
      have hh : arrows a b c b = {c} := by ext; simp [hab.symm,hbc]
      simp [hh]
    by_cases hc : i = c
    · subst i
      have hh : arrows a b c c = {a} := by ext; simp [hac.symm,hbc.symm]
      simp [hh]
    have hh : arrows a b c i = ∅ := by ext; simp [ha,hb,hc]
    simp [hh,ha,hb,hc]

theorem extends_iff (h : Missing H {a,b,c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (p : Tour V) :
    Extends (directedTriangle h hab hac hbc) p ↔
      b ∈ p.val a ∧ c ∈ p.val b ∧ a ∈ p.val c := by
  change (∀ i, arrows a b c i ⊆ p.val i) ↔ _
  constructor
  · intro hp
    exact ⟨hp a (by simp),hp b (by simp),hp c (by simp)⟩
  · rintro ⟨h1,h2,h3⟩ i j hj
    rw [mem_arrows] at hj
    rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption

theorem cycles_removed (h : Missing H {a,b,c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cycles a b c = epsilon H := by
  let q := directedTriangle h hab hac hbc
  have he (p : Tour V) : cyc p a b c = if Extends q p then 1 else 0 := by
    rw [show Extends q p ↔ _ from extends_iff h hab hac hbc p]
    by_cases h1 : b ∈ p.val a <;> by_cases h2 : c ∈ p.val b <;>
      by_cases h3 : a ∈ p.val c <;> simp [cyc,hit,h1,h2,h3]
  simp only [cycles,he,← sum_filter,sum_const,nsmul_eq_mul,mul_one,count_fill]

end Schrijver.Triangle

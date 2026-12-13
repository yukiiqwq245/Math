import Schrijver.Targets

/-! # One movable end per internal pair and all exterior ends -/
noncomputable section
namespace Schrijver.Closure
open Real Finset Port Network Cutset
open scoped Classical

variable {A : Type} {E K D X Y : Finset A} {p : A → A} {a : A} {b : ℕ}

def admissible (p : A → A) (E : Finset A) (b : ℕ) (X : Finset A) :=
  (powersetCard b E).filter fun D =>
    (∀ a ∈ E, p a ∈ E → (a ∈ D ↔ p a ∈ D)) ∧
    (∀ a ∈ E, p a ∉ E → (a ∈ D ↔ a ∈ X))

theorem adm_mem : D ∈ admissible p E b X ↔ (D ⊆ E ∧ D.card = b) ∧
    (∀ a ∈ E, p a ∈ E → (a ∈ D ↔ p a ∈ D)) ∧
    (∀ a ∈ E, p a ∉ E → (a ∈ D ↔ a ∈ X)) := by
  simp [admissible]

variable [Fintype A]

def movable (p : A → A) (E : Finset A) (a : A) : Prop :=
  p a ∉ E ∨ Fintype.equivFin A a < Fintype.equivFin A (p a)

theorem mate_free (hi : Function.Involutive p) (hn : ∀ a ∈ E, p a ≠ a)
    (ha : a ∈ E) (hp : p a ∈ E) : movable p E (p a) ↔ ¬ movable p E a := by
  have hc : Fintype.equivFin A (p a) ≠ Fintype.equivFin A a :=
    fun h => hn _ ha ((Fintype.equivFin A).injective h)
  simp only [movable,hi a,ha,hp,not_true_eq_false,false_or,not_lt]
  exact lt_iff_le_and_ne.trans (and_iff_left hc)

theorem free_choice (hi : Function.Involutive p) (hn : ∀ a ∈ E, p a ≠ a)
    (hd : D ∈ admissible p E b X) (ha : a ∈ E) :
    ∃ x ∈ E, movable p E x ∧ (x ∈ D ↔ a ∈ D) := by
  by_cases h : movable p E a
  · exact ⟨a,ha,h,Iff.rfl⟩
  have hp : p a ∈ E := by by_contra ht; exact h (.inl ht)
  exact ⟨p a,hp,(mate_free hi hn ha hp).mpr h,((adm_mem.mp hd).2.1 a ha hp).symm⟩

theorem fixed_ext (hi : Function.Involutive p) (hn : ∀ a ∈ E, p a ≠ a)
    (hd : D ∈ admissible p E b X) (hk : K ∈ admissible p E b X)
    (hs : ∀ x ∈ E, ¬movable p E x → (x ∈ D ↔ x ∈ K)) : D = K := by
  obtain ⟨⟨hd,_⟩,h1,h2⟩ := adm_mem.mp hd
  obtain ⟨⟨hk,_⟩,k1,k2⟩ := adm_mem.mp hk
  ext x
  by_cases hx : x ∈ E
  · by_cases hp : p x ∈ E
    · by_cases h : movable p E x
      · exact (h1 x hx hp).trans ((hs _ hp (fun h' => (mate_free hi hn hx hp).mp h' h)).trans
          (k1 x hx hp).symm)
      exact hs x hx h
    exact (h2 x hx hp).trans (k2 x hx hp).symm
  exact iff_of_false (fun h => hx (hd h)) (fun h => hx (hk h))

end Schrijver.Closure

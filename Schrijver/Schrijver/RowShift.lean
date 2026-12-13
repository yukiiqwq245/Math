import Schrijver.Model

/-! # A marked transfer between two subsets -/
noncomputable section
namespace Schrijver.Rows
open Real Finset
open scoped Classical

abbrev Duo (V : Type) := Finset V × Finset V

def family {V : Type} (S : Finset V) (a b : ℕ) :=
  S.powersetCard a ×ˢ S.powersetCard b

def mass {V : Type} (S : Finset V) (a b : ℕ) (Z : Duo V → ℝ) :=
  ∑ P ∈ family S a b, Z P

variable {V : Type} {S : Finset V} {P : Duo V} {a b : ℕ} {x y : V}

@[simp] theorem mem_family :
    P ∈ family S a b ↔ (P.1 ⊆ S ∧ P.1.card = a) ∧ (P.2 ⊆ S ∧ P.2.card = b) := by
  simp [family]

def both (P : Duo V) := P.1 ∩ P.2
def left (P : Duo V) := P.1 \ P.2
def right (P : Duo V) := P.2 \ P.1
def emptyAt (S : Finset V) (P : Duo V) := S \ (P.1 ∪ P.2)
def spread (P : Duo V) (x : V) : Duo V := (insert x P.1,P.2.erase x)
def reduceAt (P : Duo V) (x : V) : Duo V := (P.1.erase x, insert x P.2)

theorem left_sum (h : P ∈ family S a b) :
    (left P).card + (both P).card = a :=
  (card_sdiff_add_card_inter _ _).trans (mem_family.mp h).1.2

theorem right_sum (h : P ∈ family S a b) :
    (right P).card + (both P).card = b := by
  rw [right,both,inter_comm,card_sdiff_add_card_inter,(mem_family.mp h).2.2]

theorem left_real (h : P ∈ family S a b) :
    ((left P).card:ℝ) = a - (both P).card :=
  eq_sub_of_add_eq (by exact_mod_cast left_sum h)

theorem right_real (h : P ∈ family S a b) :
    ((right P).card:ℝ) = b - (both P).card :=
  eq_sub_of_add_eq (by exact_mod_cast right_sum h)

theorem shift_in (h : P ∈ family S a (b+1)) (hx : x ∈ right P) :
    spread P x ∈ family S (a+1) b ∧ x ∈ left (spread P x) := by
  obtain ⟨⟨hl,ha⟩,hr,hb⟩ := mem_family.mp h
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
  refine ⟨mem_family.mpr ⟨⟨insert_subset (hr h1) hl,?_⟩,erase_subset _ _ |>.trans hr,?_⟩,?_⟩
  · rw [spread,card_insert_of_notMem h2,ha]
  · rw [spread,card_erase_of_mem h1,hb]; rfl
  · simp [left,spread]

theorem shift_back (h : P ∈ family S (a+1) b) (hx : x ∈ left P) :
    reduceAt P x ∈ family S a (b+1) ∧ x ∈ right (reduceAt P x) := by
  obtain ⟨⟨hl,ha⟩,hr,hb⟩ := mem_family.mp h
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
  refine ⟨mem_family.mpr ⟨⟨(erase_subset _ _).trans hl,?_⟩,insert_subset (hl h1) hr,?_⟩,?_⟩
  · rw [reduceAt,card_erase_of_mem h1,ha]; rfl
  · rw [reduceAt,card_insert_of_notMem h2,hb]
  · simp [right,reduceAt]

theorem shift_left_inv (hx : x ∈ right P) : reduceAt (spread P x) x = P := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
  simp [spread,reduceAt,erase_insert h2,insert_erase h1]

theorem shift_right_inv (hx : x ∈ left P) : spread (reduceAt P x) x = P := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
  simp [spread,reduceAt,erase_insert h2,insert_erase h1]

theorem both_spread (hx : x ∈ right P) : both (spread P x) = both P := by
  obtain ⟨_,h2⟩ := mem_sdiff.mp hx
  ext i
  simp only [both,spread,mem_inter,mem_insert,mem_erase]
  grind

end Schrijver.Rows

import Schrijver.Spread

/-! # Moving a selection from a double to an empty position -/
noncomputable section
namespace Schrijver.Rows
open Real Finset
open scoped Classical

variable {V : Type} {S : Finset V} {P : Duo V} {a b : ℕ} {x y : V}

def send (P : Duo V) (xy : V × V) : Duo V := (P.1,insert xy.2 (P.2.erase xy.1))
def back (P : Duo V) (xy : V × V) : Duo V := send P xy.swap
def source (S : Finset V) (P : Duo V) := both P ×ˢ emptyAt S P
def target (P : Duo V) := left P ×ˢ right P

variable {z : V × V}

theorem source_iff : z ∈ source S P ↔
    (z.1 ∈ P.1 ∧ z.1 ∈ P.2) ∧ z.2 ∈ S ∧ z.2 ∉ P.1 ∧ z.2 ∉ P.2 := by
  simp [source,both,emptyAt]

theorem target_iff : z ∈ target P ↔
    (z.1 ∈ P.1 ∧ z.1 ∉ P.2) ∧ z.2 ∈ P.2 ∧ z.2 ∉ P.1 := by
  simp [target,left,right]

theorem send_in (h : P ∈ family S a b) (hz : z ∈ source S P) :
    send P z ∈ family S a b ∧ z ∈ target (send P z) := by
  obtain ⟨hl,hr,hb⟩ := mem_family.mp h
  obtain ⟨⟨h1,h2⟩,h3,h4,h5⟩ := source_iff.mp hz
  have h6 : z.1 ≠ z.2 := fun e => h4 (e ▸ h1)
  refine ⟨mem_family.mpr ⟨hl,insert_subset h3 ((erase_subset _ _).trans hr),?_⟩,?_⟩
  · have hh := card_pos.mpr (show P.2.Nonempty from ⟨_,h2⟩)
    rw [send,card_insert_of_notMem (by simp [h5] : z.2 ∉ P.2.erase z.1),
      card_erase_of_mem h2]
    omega
  · simp [target_iff,send,h1,h6,h4]

theorem back_in (h : P ∈ family S a b) (hz : z ∈ target P) :
    back P z ∈ family S a b ∧ z ∈ source S (back P z) := by
  obtain ⟨hl,hr,hb⟩ := mem_family.mp h
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := target_iff.mp hz
  have h6 : z.2 ≠ z.1 := fun e => h4 (e.symm ▸ h1)
  refine ⟨mem_family.mpr ⟨hl,insert_subset (hl.1 h1) ((erase_subset _ _).trans hr),?_⟩,?_⟩
  · have hh := card_pos.mpr (show P.2.Nonempty from ⟨_,h3⟩)
    change (insert z.1 (P.2.erase z.2)).card = b
    rw [card_insert_of_notMem (by simp [h2] : z.1 ∉ P.2.erase z.2),card_erase_of_mem h3]
    omega
  · simp [source_iff,back,send,h1,h6,h4,hr h3]

theorem back_send (hz : z ∈ source S P) : back (send P z) z = P := by
  obtain ⟨⟨_,h2⟩,_,_,h5⟩ := source_iff.mp hz
  have hn : z.2 ∉ P.2.erase z.1 := fun he => h5 (mem_erase.mp he).2
  simp [send,back,erase_insert hn,insert_erase h2]

theorem send_back (hz : z ∈ target P) : send (back P z) z = P := by
  obtain ⟨⟨_,h2⟩,h3,_⟩ := target_iff.mp hz
  have hn : z.1 ∉ P.2.erase z.2 := fun he => h2 (mem_erase.mp he).2
  simp [send,back,erase_insert hn,insert_erase h3]

theorem left_send (hz : z ∈ source S P) :
    left (send P z) = insert z.1 (left P) := by
  obtain ⟨⟨h1,h2⟩,_,h4,h5⟩ := source_iff.mp hz
  ext x
  simp only [left,send,mem_sdiff,mem_insert,mem_erase]
  grind

end Schrijver.Rows

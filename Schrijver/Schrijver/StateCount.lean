import Schrijver.State
import Schrijver.Expansion

/-! # Counting unused balanced choices -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {m : Sys V} {i j : V} {d : ℕ}

theorem admissible_card (G : SimpleGraph V) (S : Finset V) :
    (admissible G S).card = (states G S).card * (locals G (univ \ S)).card := by
  rw [← card_product]
  refine card_bij' (fun X _ => (trim S X,trim (univ \ S) X))
    (fun p _ => patch S p.1 p.2) (fun X h => mem_product.mpr (from_admissible h)) ?_ ?_ ?_
  · rintro ⟨X,Y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact to_admissible (mem_states.mp hx) (mem_locals.mp hy)
  · intro X _
    funext i
    by_cases hi : i ∈ S <;> simp [patch,trim,hi]
  · rintro ⟨X,Y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    have ha : State G S X := mem_states.mp hx
    have hb : Local G (univ \ S) Y := mem_locals.mp hy
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi,ha.off i hi]
    · funext i
      by_cases hi : i ∈ S
      · have hn : i ∉ univ \ S := by simp [hi]
        simp [hi,hb.off i hn]
      · simp [hi]

def central (d : ℕ) := d.choose (d/2)

theorem list_locals (he : EvenDegrees G) (S : Finset V) :
    locals G S = Fintype.piFinset (fun i => if i ∈ S then
      (nbr G i).powersetCard (deg G i/2) else {∅}) := by
  ext X
  rw [mem_locals,Fintype.mem_piFinset]
  constructor
  · intro h i
    by_cases hi : i ∈ S
    · rw [if_pos hi,mem_powersetCard]
      exact ⟨h.sub i,by have := h.bal i hi; omega⟩
    · simp [hi,h.off i hi]
  · intro hh
    constructor
    · intro i
      have hx := hh i
      split at hx
      · exact (mem_powersetCard.mp hx).1
      · rw [mem_singleton.mp hx]; exact empty_subset _
    · intro i hi
      have hx := hh i
      rw [if_pos hi,mem_powersetCard] at hx
      obtain ⟨a,ha⟩ := he i
      omega
    · intro i hi
      have hx := hh i
      simpa [hi] using hx

theorem locals_card (he : EvenDegrees G) (S : Finset V) :
    (locals G S).card = ∏ i ∈ S, central (deg G i) := by
  rw [list_locals he,Fintype.card_piFinset]
  refine (prod_congr rfl (g:=fun i => if i ∈ S then central (deg G i) else 1) ?_).trans ?_
  · intro i _
    by_cases hi : i ∈ S
    · rw [if_pos hi,if_pos hi,card_powersetCard]; rfl
    · simp [hi]
  · rw [← prod_filter]
    simp

end Schrijver.Loop

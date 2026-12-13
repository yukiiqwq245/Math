import Schrijver.Terminals

/-! # Exact size of a fibre of independent terminal selections -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B : Finset V} {v i : V}
  {T : Finset (V × V)}

def choices (F : Finset V) (useIt : Prop) [Decidable useIt] :=
  if useIt then F.image (fun j => ({j} : Finset V)) else {∅}

omit [Fintype V] in
theorem choices_card (F : Finset V) (b : Prop) [Decidable b] :
    (choices F b).card = if b then F.card else 1 := by
  by_cases h : b
  · rw [choices,if_pos h,if_pos h]
    exact card_image_of_injOn (fun i _ j _ he => by simpa using he)
  · rw [choices,if_neg h,if_neg h,card_singleton]

omit [Fintype V] in
theorem choices_rule {F R : Finset V} {b : Prop} [Decidable b] :
    R ∈ choices F b ↔ R ⊆ F ∧ R.card = if b then 1 else 0 := by
  by_cases h : b
  · rw [choices,if_pos h,if_pos h,mem_image,card_eq_one]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨singleton_subset_iff.mpr hx,x,rfl⟩
    · rintro ⟨ha,x,rfl⟩
      exact ⟨x,singleton_subset_iff.mp ha,rfl⟩
  · rw [choices,if_neg h,if_neg h,mem_singleton,card_eq_zero]
    exact ⟨fun he => ⟨by rw [he]; exact empty_subset _,he⟩,And.right⟩

def draws (G : SimpleGraph V) (S : Finset V) (v : V) (B : Finset V) :=
  Fintype.piFinset fun i => choices (free G S v i) (i ∈ B)

theorem drawings (hb : B ⊆ near G S v) :
    rows T ∈ draws G S v B ↔ T ∈ terms G S v ∧ groups T = B := by
  simp only [draws,Fintype.mem_piFinset,choices_rule,mem_terms]
  constructor
  · intro h
    have he : groups T = B := by
      ext i
      rw [mem_groups,← card_pos,(h i).2]
      by_cases hi : i ∈ B <;> simp [hi]
    refine ⟨⟨?_,?_⟩,he⟩
    · rintro ⟨i,j⟩ hij
      have hi : i ∈ groups T := mem_groups.mpr ⟨j,mem_rows.mpr hij⟩
      exact mem_slots.mpr ⟨hb (he ▸ hi),(h i).1 (mem_rows.mpr hij)⟩
    · rintro ⟨i,j⟩ hij ⟨a,b⟩ hab ha
      change i = a at ha
      subst a
      have hc : (rows T i).card ≤ 1 := by rw [(h i).2]; split <;> omega
      exact Prod.ext rfl (card_le_one.mp hc j (mem_rows.mpr hij) b (mem_rows.mpr hab))
  · rintro ⟨⟨hu,hi⟩,rfl⟩ i
    exact ⟨rows_sub hu i,hi.row_card i⟩

theorem choices_total (hb : B ⊆ near G S v) :
    ((terms G S v).filter (fun T => groups T = B)).card = ∏ i ∈ B, q G S v i := by
  have he : ((terms G S v).filter (fun T => groups T = B)).card = (draws G S v B).card := by
    refine card_bij' (fun T _ => rows T) (fun X _ => bits X) ?_ ?_ ?_ ?_
    · exact fun _ ht => (drawings hb).mpr (mem_filter.mp ht)
    · intro X hx
      exact mem_filter.mpr ((drawings hb).mp (by rw [rows_bits]; exact hx))
    · exact fun _ _ => bits_rows _
    · exact fun _ _ => rows_bits _
  rw [he,draws,Fintype.card_piFinset]
  simp_rw [choices_card]
  rw [← prod_filter (fun i => i ∈ B) (fun i => (free G S v i).card)]
  have h : univ.filter (fun i => i ∈ B) = B := by ext; simp
  rw [h]; rfl

end Schrijver.Loop

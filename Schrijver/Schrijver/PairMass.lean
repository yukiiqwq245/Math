import Schrijver.PairInverse

/-! # Counting all completions after marking two rows -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}

omit [Fintype V] in
theorem link_record (hx : Directs G X) (u v : V) : Link G u v (record u v X) := by
  intro e
  simp only [record,image_swap,Equiv.swap_apply_left,hx.reverse e]

theorem Twins.strip (h : Twins G u v) (hx : X ∈ scored G r) :
    project (cutPair G u v) X ∈ completes G u v r (record u v X) := by
  obtain ⟨hx,hs⟩ := mem_scored.mp hx
  have hy := project_dir (cut_le G u v) hx
  refine mem_completes.mpr ⟨hy,link_record hx u v,fun i hi => ?_⟩
  rw [← rebuild_card h hy hi,h.recover hx,hs]

theorem Twins.glue (h : Twins G u v) (hp : P ∈ family (nbr G v) (r u) (r v))
    (hy : Y ∈ completes G u v r P) : rebuild G u v P Y ∈ scored G r := by
  obtain ⟨hy,hl,hs⟩ := mem_completes.mp hy
  refine mem_scored.mpr ⟨h.rebuild_dir hp hl hy,fun i => ?_⟩
  by_cases hi : i = u
  · subst i
    rw [left_row,card_image_of_injective _ (Equiv.swap u v).injective,(mem_family.mp hp).1.2]
  by_cases hi' : i = v
  · subst i; rw [right_row h.ne,(mem_family.mp hp).2.2]
  rw [rebuild_card h hy ⟨hi,hi'⟩,hs i ⟨hi,hi'⟩]

theorem Twins.split (h : Twins G u v) (r : V → ℕ) :
    count G r = mass (nbr G v) (r u) (r v) (weight G u v r) := by
  have he : (scored G r).card =
      ((family (nbr G v) (r u) (r v)).sigma (completes G u v r)).card := by
    refine card_bij' (fun X _ => ⟨record u v X,project (cutPair G u v) X⟩)
      (fun t _ => rebuild G u v t.1 t.2) ?_ ?_ ?_ ?_
    · intro X hx
      obtain ⟨hd,hr⟩ := mem_scored.mp hx
      exact mem_sigma.mpr ⟨h.record_mem hd (hr u) (hr v),h.strip hx⟩
    · intro t ht
      exact h.glue (mem_sigma.mp ht).1 (mem_sigma.mp ht).2
    · intro X hx
      exact h.recover (mem_scored.mp hx).1
    · rintro ⟨P,Y⟩ ht
      have hy : Directs (cutPair G u v) Y := (mem_completes.mp (mem_sigma.mp ht).2).1
      simp only [record_new h,project_new _ hy]
  rw [count,he,card_sigma,Nat.cast_sum]
  rfl

theorem weight_off {s : V → ℕ} (h : ∀ i, others u v i → r i = s i) :
    weight G u v r = weight G u v s := by
  funext P
  have he : completes G u v r P = completes G u v s P := by
    ext Y
    rw [mem_completes,mem_completes]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i =>
      forall_congr' (fun hi => ?_)
    rw [h i hi]
  rw [weight,weight,he]

end Schrijver.Transfer

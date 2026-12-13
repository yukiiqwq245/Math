import Schrijver.PairProduct

/-! # The cost of adding pairs to an active simple graph -/
noncomputable section
namespace Schrijver.Network
open Real Finset Port
open scoped Classical

open Loop

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
  {p : V × V → V × V}


@[reducible] local instance : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)

def combine (G : SimpleGraph V) (S : Finset V) (p : V × V → V × V) :=
  join (inside G S) (swapInside G S) p

theorem combine_pairs (hp : Pairs J p) (hd : Disjoint (inside G S) J) :
    Pairs (inside G S ∪ J) (combine G S p) ∧ Stable (combine G S p) (inside G S) ∧
    Stable (combine G S p) J := by
  have hs : (inside G S ∪ J) \ inside G S = J := by
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,disjoint_right.mp hd h⟩⟩
  have hh := pair_join (show inside G S ⊆ inside G S ∪ J from subset_union_left)
    (by_swap G S) (q:=p) (by erw [hs]; exact hp)
  exact ⟨hh.1,hh.2,by rw [← hs]; exact hh.1.stable.diff hh.2⟩

theorem combine_base (G : SimpleGraph V) (S : Finset V) (p : V × V → V × V)
    (hb : b ∈ inside G S) : combine G S p b = swapInside G S b :=
  if_pos hb

theorem combine_extra (hd : Disjoint (inside G S) J) (p : V × V → V × V) (hb : b ∈ J) :
    combine G S p b = p b := if_neg (disjoint_right.mp hd hb)

theorem same_base (hp : Pairs J p) (hd : Disjoint (inside G S) J) :
    classes (inside G S) (combine G S p) = classes (inside G S) (swapInside G S) :=
  same_classes (combine_pairs hp hd).2.1 (by_swap G S).stable (fun _ => combine_base G S p)

theorem combined_mass (hp : Pairs J p) (hd : Disjoint (inside G S) J) :
    mass Prod.fst (deg G) (combine G S p) (inside G S ∪ J) = attachedMass G S J p := by
  obtain ⟨_,ha,hb⟩ := combine_pairs hp hd
  erw [mass,class_product hd ha hb,same_base hp hd,
    same_classes hb hp.stable (fun _ => combine_extra hd p)]
  symm
  refine sum_bij' (fun X _ => bits X) (fun T _ => rows T) ?_ ?_
    (fun X _ => rows_bits _) (fun T _ => bits_rows _) (fun _ _ => rfl)
  · intro X hx
    rwa [code_bits,← mem_codes]
  · intro T ht
    rwa [mem_codes,← code_bits,bits_rows]

theorem attached_bound (he : EvenDegrees G) (hp : Pairs J p) (hl : 1 ≤ l)
    (hd : Disjoint (inside G S) J) (hw : ∀ b ∈ J, b.1 ∈ S)
    (hc : ∀ i ∈ S, size G S i + occ Prod.fst J i + l ≤ deg G i)
    (hz : ∀ i ∈ S, occ Prod.fst J i ≤ z) :
    attachedMass G S J p ≤ exp (totalRate Prod.fst p J l z) * F G S := by
  obtain ⟨h,_,hb⟩ := combine_pairs hp hd
  have hf : Filling Prod.fst (deg G) (combine G S p) (inside G S) J S l z := by
    refine ⟨⟨h.inv,h.stable,fun b hb => (h.move b).mpr hb⟩,hd,hb,?_,?_,
      fun i j _ => graph_simple (fun _ => combine_base G S p) i j,hz⟩
    · rintro ⟨i,j⟩ h
      exact (mem_union.mp h).elim (fun hi => (mem_near.mp (mem_inside.mp hi)).1)
        (hw _)
    · intro i hi
      rw [occ_union _ hd,inside,occ_bits]
      exact hc i hi
  have hh := hf.bound hl
  erw [combined_mass hp hd] at hh
  have h0 : mass Prod.fst (deg G) (combine G S p) (inside G S) = F G S := by
    rw [← graph_mass he S,mass,mass,same_base hp hd]
  have ht : totalRate Prod.fst (combine G S p) J l z = totalRate Prod.fst p J l z := by
    rw [totalRate,totalRate]
    congr 1
    exact sum_congr rfl fun b hb => by rw [combine_extra hd p hb]
  rwa [h0,ht] at hh

end Schrijver.Network

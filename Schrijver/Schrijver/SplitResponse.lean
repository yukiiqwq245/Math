import Schrijver.SplitFlags

/-! # Bounding the partition function by the two boundary responses -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
  {X Y : Row V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
  {m : Sys V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}

@[reducible] local instance : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)

def triple (G : SimpleGraph V) (U R : Finset V) (X : Row V) :=
  (neck G U X,piece G U X,piece G R X)

theorem triple_one (hs : Disjoint U R) :
    Set.InjOn (triple G U R) (↑(codes G (U ∪ R)) : Set (Row V)) := by
  intro X hx Y hy hh
  have ha := mem_codes.mp hx
  have hb := mem_codes.mp hy
  simp only [triple,Prod.mk.injEq] at hh
  have hu : portion U X = portion U Y := by
    rw [← piece_neck ha,← piece_neck hb,hh.1,hh.2.1]
  have hr : portion R X = portion R Y := by
    rw [← piece_neck ha,← piece_neck hb,← swap_neck ha hs,← swap_neck hb hs,hh.1,hh.2.2]
  exact (assemble ha).trans ((show (fun i => portion U X i ∪ portion R X i) =
    (fun i => portion U Y i ∪ portion R Y i) by rw [hu,hr]).trans (assemble hb).symm)

theorem split_response (he : EvenDegrees G) (hs : Disjoint U R) :
    F G (U ∪ R) ≤ ∑ D ∈ (Subdivision.boundary G U).powerset,
      response G U D * response G R (D.image Prod.swap) := by
  let T := ((Subdivision.boundary G U).powerset ×ˢ (codes G U ×ˢ codes G R))
  let w (D : Finset (V × V) × Row V × Row V) :=
    weight G (fun i => D.2.1 i ∪ rows D.1 i) *
      weight G (fun i => D.2.2 i ∪ rows (D.1.image Prod.swap) i)
  have ht : (codes G (U ∪ R)).image (triple G U R) ⊆ T := by
    intro x h
    obtain ⟨X,hX,rfl⟩ := mem_image.mp h
    have ha := mem_codes.mp hX
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_product.mpr ⟨piece_ok ha U,piece_ok ha R⟩⟩
  have h1 : F G (U ∪ R) = ∑ D ∈ (codes G (U ∪ R)).image (triple G U R), w D := by
    rw [expansion he,sum_image (triple_one hs)]
    refine sum_congr rfl fun X hx => ?_
    have ha := mem_codes.mp hx
    simp only [w,triple,swap_neck ha hs,piece_neck ha,← portion_weight he ha hs]
  rw [h1]
  refine (sum_le_sum_of_subset_of_nonneg ht (f:=w)
    (fun _ _ _ => mul_nonneg (weight_nn _ _) (weight_nn _ _))).trans_eq ?_
  simp only [T,sum_product,w,response,sum_mul_sum]

end Schrijver.Cutset

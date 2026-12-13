import Schrijver.FrameShape

/-! # Suppressing subdivisions in the partition sum -/
noncomputable section
namespace Schrijver.Subdivision
open Real Finset Port Loop Network Sum
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
  {p : V × V → V × V}


variable {Y' : Row (Node V)}

namespace Frame
variable (h : Frame G U J)
include h

theorem insert_weight (hp : Pairs J p) (he : EvenDegrees G) (hu : S ⊆ U)
    (hx : Allowed G S X) (hr : R ⊆ J) :
    weight (graph G U hp) (insertPairs p X R) = weight G (fun i => X i ∪ rows R i) := by
  rw [weight,Fintype.prod_sum_type,prod_eq_one (fun b _ => term_r hp hr X G U b),mul_one,weight]
  exact prod_congr rfl (fun i _ => h.term_l hp he hu hx hr i)

theorem suppress (hp : Pairs J p) (he : EvenDegrees G) (hu : S ⊆ U)
    (hl : ∀ b ∈ J, b.1 ∈ S) :
    F (graph G U hp) (extSet S J) = attachedMass G S J p := by
  rw [expansion (h.even hp he),attachedMass,← sum_product']
  let H := graph G U hp
  let C := (codes H (extSet S J)).filter (Good H)
  have hcut : (∑ Y ∈ C, weight H Y) = ∑ Y ∈ codes H (extSet S J), weight H Y := by
    refine sum_subset (filter_subset _ _) (fun Y hy hn => ?_)
    exact bad_zero (mem_codes.mp hy) (fun hh => hn (mem_filter.mpr ⟨hy,hh⟩))
  rw [← hcut]
  symm
  refine sum_bij' (fun x _ => insertPairs p x.1 x.2) (fun Y _ => (project Y,extra Y))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,hr⟩ := mem_product.mp hx
    exact mem_filter.mpr ⟨mem_codes.mpr (allowed_insert hp hu hl (mem_codes.mp hx) hr),
      insert_good G U hp _ hr⟩
  · intro Y hy
    obtain ⟨hy,hg⟩ := mem_filter.mp hy
    exact mem_product.mpr ⟨mem_codes.mpr (allowed_project (mem_codes.mp hy)),
      extra_closed (mem_codes.mp hy) hg⟩
  · intro x _
    simp only [project_insert,extra_insert]
  · intro Y hy
    obtain ⟨hy,hg⟩ := mem_filter.mp hy
    exact insert_project (mem_codes.mp hy) hg
  · intro x hx
    obtain ⟨hx,hr⟩ := mem_product.mp hx
    exact (attached_weight G _ _).trans
      (h.insert_weight hp he hu (mem_codes.mp hx) (mem_classes.mp hr).1).symm

end Frame

end Schrijver.Subdivision

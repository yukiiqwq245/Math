import Schrijver.Opposite

/-! # Splitting a configuration at a cut -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
  {X Y : Row V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
  {m : Sys V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}

@[reducible] local instance : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)

def piece (G : SimpleGraph V) (U : Finset V) (X : Row V) := fun i => X i ∩ near G U i
def neck (G : SimpleGraph V) (U : Finset V) (X : Row V) := bits X ∩ Subdivision.boundary G U
def portion (U : Finset V) (X : Row V) := fun i => if i ∈ U then X i else ∅

theorem piece_ok (hx : Allowed G S X) (U : Finset V) : piece G U X ∈ codes G U := by
  refine mem_codes.mpr ⟨fun _ => inter_subset_right,fun i j => ?_⟩
  exact mem_inter.trans ((and_congr (hx.sym i j) near_sym).trans mem_inter.symm)

theorem neck_mem (hx : Allowed G S X) :
    (i,j) ∈ neck G U X ↔ j ∈ X i ∧ i ∈ U ∧ j ∉ U := by
  simp only [neck,mem_inter,mem_bits,boundary_mem]
  exact and_congr_right fun h => ⟨fun a => a.2,fun a => ⟨mem_nbr.mp (hx.sub_nbr i h),a⟩⟩

theorem piece_neck (hx : Allowed G S X) (U : Finset V) :
    (fun i => piece G U X i ∪ rows (neck G U X) i) = portion U X := by
  ext i j
  have hh : j ∈ X i → G.Adj i j := fun h => mem_nbr.mp (hx.sub_nbr i h)
  by_cases hi : i ∈ U <;>
    simp [piece,portion,hi,neck_mem hx]
  tauto

theorem swap_neck (hx : Allowed G (U ∪ R) X) (hs : Disjoint U R) :
    (neck G U X).image Prod.swap = neck G R X := by
  ext ⟨i,j⟩
  have he : (i,j) ∈ (neck G U X).image Prod.swap ↔ (j,i) ∈ neck G U X := by
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,ha,hb⟩ := mem_image.mp h
      cases hb
      exact ha
    · exact fun h => mem_image.mpr ⟨(j,i),h,rfl⟩
  rw [he,neck_mem hx,neck_mem hx,hx.sym j i]
  refine and_congr_right fun h => ?_
  obtain ⟨h1,h2,_⟩ := mem_near.mp (hx.sub i h)
  rw [mem_union] at h1 h2
  have h3 : i ∈ U → i ∉ R := fun h => disjoint_left.mp hs h
  have h4 : j ∈ U → j ∉ R := fun h => disjoint_left.mp hs h
  tauto

theorem portion_weight (he : EvenDegrees G) (hx : Allowed G (U ∪ R) X) (hs : Disjoint U R) :
    weight G X = weight G (portion U X) * weight G (portion R X) := by
  rw [weight,weight,weight,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ U
  · simp [portion,hi,disjoint_left.mp hs hi,mu_zero (he i)]
  by_cases hj : i ∈ R
  · simp [portion,hi,hj,mu_zero (he i)]
  have h0 : X i = ∅ := eq_empty_of_forall_notMem fun j hj' =>
    (mem_union.mp (mem_near.mp (hx.sub i hj')).1).elim hi hj
  simp [portion,hi,hj,h0,mu_zero (he i)]

theorem assemble (hx : Allowed G (U ∪ R) X) :
    X = fun i => portion U X i ∪ portion R X i := by
  ext i j
  have hh : j ∈ X i → i ∈ U ∨ i ∈ R := fun h => mem_union.mp (mem_near.mp (hx.sub i h)).1
  by_cases hi : i ∈ U <;> by_cases hj : i ∈ R <;> simp [portion,hi,hj]
  tauto

end Schrijver.Cutset

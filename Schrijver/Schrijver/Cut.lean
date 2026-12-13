import Schrijver.LoopModel

/-! # Splitting off the star of a vertex -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {X Y : Row V} {B : Finset V} {v i j : V}

def drop (v : V) (X : Row V) := fun i => if i = v then ∅ else (X i).erase v
def extend (v : V) (B : Finset V) (Y : Row V) :=
  fun i => if i = v then B else if i ∈ B then insert v (Y i) else Y i

omit [Fintype V] in
theorem drop_iff : j ∈ drop v X i ↔ i ≠ v ∧ j ≠ v ∧ j ∈ X i := by
  by_cases h : i = v <;> simp [drop,h]

theorem Allowed.delete (h : Allowed G S X) (v : V) : Allowed G (S.erase v) (drop v X) := by
  constructor
  · intro i j hj
    obtain ⟨hi,hj,he⟩ := drop_iff.mp hj
    obtain ⟨a,b,c⟩ := mem_near.mp (h.sub _ he)
    exact mem_near.mpr ⟨mem_erase.mpr ⟨hi,a⟩,mem_erase.mpr ⟨hj,b⟩,c⟩
  · intro i j
    rw [drop_iff,drop_iff,h.sym i j]
    tauto

theorem Allowed.avoids (h : Allowed G (S.erase v) X) (i : V) : v ∉ X i :=
  fun hx => (mem_erase.mp (mem_near.mp (h.sub i hx)).2.1).1 rfl

theorem Allowed.vacant (h : Allowed G (S.erase v) X) : X v = ∅ :=
  eq_empty_of_forall_notMem fun i hx => h.avoids i ((h.sym _ _).mp hx)

theorem extend_iff (hb : B ⊆ near G S v) (hy : Allowed G (S.erase v) Y) :
    j ∈ extend v B Y i ↔ (i=v ∧ j∈B) ∨ (j=v ∧ i∈B) ∨ j∈Y i := by
  have hv : v ∉ B := fun h => self_not_near G S v (hb h)
  by_cases hi : i = v
  · simp [hi,extend,hv,hy.vacant]
  · by_cases hx : i ∈ B <;> simp [extend,hi,hx]

theorem Allowed.lift (h : Allowed G (S.erase v) Y) (hb : B ⊆ near G S v) :
    Allowed G S (extend v B Y) := by
  constructor
  · intro i j hj
    rcases (extend_iff hb h).mp hj with ⟨rfl,hb1⟩|⟨rfl,hi⟩|hy1
    · exact hb hb1
    · exact near_sym.mpr (hb hi)
    · obtain ⟨hi,hj,e⟩ := mem_near.mp (h.sub _ hy1)
      exact mem_near.mpr ⟨(mem_erase.mp hi).2,(mem_erase.mp hj).2,e⟩
  · intro i j
    rw [extend_iff hb h,extend_iff hb h,h.sym i j]
    tauto

theorem extend_drop (h : Allowed G S X) (v : V) :
    extend v (X v) (drop v X) = X := by
  ext i j
  rw [extend_iff (h.sub _) (h.delete v),drop_iff]
  by_cases hi : i = v
  · subst i
    have hx : v ∉ X v := fun hv => self_not_near G S v (h.sub v hv)
    tauto
  by_cases hj : j = v
  · simp [hi,hj,h.sym i v]
  · simp [hi,hj]

theorem drop_extend (h : Allowed G (S.erase v) Y) (hb : B ⊆ near G S v) :
    drop v (extend v B Y) = Y := by
  ext i j
  rw [drop_iff,extend_iff hb h]
  by_cases hi : i = v
  · simp [hi,h.vacant]
  by_cases hj : j = v
  · simp [hj,h.avoids]
  · simp [hi,hj]

theorem split_codes (G : SimpleGraph V) (S : Finset V) (v : V) (f : Row V → ℝ) :
    ∑ X ∈ codes G S, f X =
    ∑ Y ∈ codes G (S.erase v), ∑ B ∈ (near G S v).powerset, f (extend v B Y) := by
  rw [← sum_product (f:=fun z : Row V × Finset V => f (extend v z.2 z.1))]
  symm
  refine sum_bij' (fun z _ => extend v z.2 z.1) (fun X _ => (drop v X,X v)) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hy,hb⟩ := mem_product.mp hz
    exact mem_codes.mpr ((mem_codes.mp hy).lift (mem_powerset.mp hb))
  · intro X hx
    exact mem_product.mpr ⟨mem_codes.mpr ((mem_codes.mp hx).delete v),
      mem_powerset.mpr ((mem_codes.mp hx).sub _)⟩
  · rintro ⟨Y,B⟩ h
    obtain ⟨hy,hb⟩ := mem_product.mp h
    exact Prod.ext (drop_extend (mem_codes.mp hy) (mem_powerset.mp hb)) (by simp [extend])
  · intro X hx
    exact extend_drop (mem_codes.mp hx) v
  · intro _ _; rfl

end Schrijver.Loop

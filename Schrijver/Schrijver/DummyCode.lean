import Schrijver.DummyGraph

/-! # Coloured edges under subdivision -/
noncomputable section
namespace Schrijver.Subdivision
open Real Finset Port Loop Network Sum
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
  {p : V × V → V × V}


variable {Y' : Row (Node V)}

def insertPairs (p : V × V → V × V) (X : Row V) (R : Finset (V × V)) : Row (Node V)
  | inl i => extSet (X i) (atRow Prod.fst R i)
  | inr b => if b ∈ R then {inl b.1,inr (p b)} else ∅

def project (Y : Row (Node V)) : Row V := fun i => univ.filter fun j => inl j ∈ Y (inl i)
def extra (Y : Row (Node V)) : Finset (V × V) := univ.filter fun b => inl b.1 ∈ Y (inr b)

omit [Fintype V] in
@[simp] theorem pair_ll : inl j ∈ insertPairs p X R (inl i) ↔ j ∈ X i := ext_l
omit [Fintype V] in
@[simp] theorem pair_lr : inr b ∈ insertPairs p X R (inl i) ↔ b ∈ R ∧ b.1 = i :=
  ext_r.trans mem_row
omit [Fintype V] in
@[simp] theorem pair_rl : inl i ∈ insertPairs p X R (inr b) ↔ b ∈ R ∧ b.1 = i := by
  by_cases h : b ∈ R <;> simp [insertPairs,h,eq_comm]
omit [Fintype V] in
@[simp] theorem pair_rr {a : V × V} : inr b ∈ insertPairs p X R (inr a) ↔
    a ∈ R ∧ p a = b := by
  by_cases h : a ∈ R <;> simp [insertPairs,h,eq_comm]

@[simp] theorem mem_project : j ∈ project Y' i ↔ inl j ∈ Y' (inl i) := by simp [project]
@[simp] theorem mem_extra : b ∈ extra Y' ↔ inl b.1 ∈ Y' (inr b) := by simp [extra]

@[simp] theorem project_insert (p : V × V → V × V) (X : Row V) (R : Finset (V × V)) :
    project (insertPairs p X R) = X := by ext; simp

@[simp] theorem extra_insert (p : V × V → V × V) (X : Row V) (R : Finset (V × V)) :
    extra (insertPairs p X R) = R := by ext; simp

theorem allowed_insert (hp : Pairs J p) (hu : S ⊆ U)
    (hl : ∀ b ∈ J, b.1 ∈ S) (hx : Allowed G S X) (hr : R ∈ classes J p) :
    Allowed (graph G U hp) (extSet S J) (insertPairs p X R) := by
  obtain ⟨hs,hk⟩ := mem_classes.mp hr
  constructor
  · rintro (i|a) (j|b) he
    · obtain ⟨hi,hj,e⟩ := mem_near.mp (hx.sub i (pair_ll.mp he))
      exact mem_near.mpr ⟨ext_l.mpr hi,ext_l.mpr hj,⟨hu hi,hu hj,e⟩⟩
    · obtain ⟨hb,rfl⟩ := pair_lr.mp he
      exact mem_near.mpr ⟨ext_l.mpr (hl _ (hs hb)),ext_r.mpr (hs hb),⟨hs hb,rfl⟩⟩
    · obtain ⟨ha,rfl⟩ := pair_rl.mp he
      exact mem_near.mpr ⟨ext_r.mpr (hs ha),ext_l.mpr (hl _ (hs ha)),⟨hs ha,rfl⟩⟩
    · obtain ⟨ha,rfl⟩ := pair_rr.mp he
      exact mem_near.mpr ⟨ext_r.mpr (hs ha),ext_r.mpr (hp.member (hs ha)),⟨hs ha,rfl⟩⟩
  · rintro (i|a) (j|b)
    · exact pair_ll.trans ((hx.sym i j).trans pair_ll.symm)
    · exact pair_lr.trans pair_rl.symm
    · exact pair_rl.trans pair_lr.symm
    · rw [pair_rr,pair_rr]
      exact ⟨fun ⟨h,e⟩ => e ▸ ⟨(hk _).mpr h,hp.inv a⟩,
        fun ⟨h,e⟩ => e ▸ ⟨(hk _).mpr h,hp.inv b⟩⟩

end Schrijver.Subdivision

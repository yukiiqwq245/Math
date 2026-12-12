import HKV28.Profiles

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

namespace Model

variable {n : ℕ} (r s : ℕ) (C : Table n (r+s))

lemma compatible_iff (a : State r s C.val) :
    (G r s C).compatible a ↔ ∀ i j, loads a.1 i j + loads a.2 j i = C.val i j := by
  have eq (i j) : (G r s C).x (i,j) a = (G r s C).y (i,j) a ↔
      loads a.1 i j + loads a.2 j i = C.val i j := by
    have h := bcol r s C (i,j) a.2
    have hh := star_bound (hrow r s C i) (a.1 i) j
    have hh' := star_bound (hcol r s C j) (a.2 j) i
    change shifts s a.1 i j = q r s C (i,j) - shifts r a.2 j i ↔ _
    unfold loads
    rw [← complement_iff hh.1 hh.2 hh'.1 hh'.2]
    change _ ↔ shifts s a.1 i j + shifts r a.2 j i = q r s C (i,j)
    change shifts r a.2 j i ≤ q r s C (i,j) at h
    omega
  exact ⟨fun h i j => (eq i j).mp (h (i,j)),fun h ⟨i,j⟩ => (eq i j).mpr (h i j)⟩

abbrev Closed := {a // (G r s C).compatible a}

lemma firstCol (a : Closed r s C) (j : Fin n) : ∑ i, loads a.val.1 i j = r := by
  have h := hcol r s C j
  change ∑ i, C.val i j = s+r at h
  have hh : ∑ i, loads a.val.2 j i = s := (a.val.2 j).val.property
  simp_rw [← (compatible_iff r s C a.val).mp a.property] at h
  rw [sum_add_distrib,hh] at h
  omega

lemma secondRow (a : Closed r s C) (i : Fin n) : ∑ j, loads a.val.2 j i = s := by
  have h := hrow r s C i
  have hh : ∑ j, loads a.val.1 i j = r := (a.val.1 i).val.property
  simp_rw [← (compatible_iff r s C a.val).mp a.property] at h
  rw [sum_add_distrib,hh] at h
  omega

def toSplit (a : Closed r s C) : Split r s C :=
  ⟨(⟨loads a.val.1,fun i => (a.val.1 i).val.property,firstCol r s C a⟩,
    ⟨trans (loads a.val.2),secondRow r s C a,fun j => (a.val.2 j).val.property⟩),
    by apply Subtype.ext; exact funext fun i => funext fun j =>
      (compatible_iff r s C a.val).mp a.property i j⟩

lemma sumCell (x : Split r s C) (i j : Fin n) :
    x.val.1.val i j + x.val.2.val i j = C.val i j :=
  congrArg (fun D : Table n (r+s) => D.val i j) x.property

def fromSplit (x : Split r s C) : Closed r s C :=
  ⟨(fun i => ⟨⟨x.val.1.val i,x.val.1.property.1 i⟩,fun j =>
       (Nat.le_add_right _ _).trans_eq (sumCell r s C x i j)⟩,
    fun j => ⟨⟨fun i => x.val.2.val i j, x.val.2.property.2 j⟩,fun i =>
       (Nat.le_add_left _ _).trans_eq (sumCell r s C x i j)⟩),
    (compatible_iff r s C _).mpr (sumCell r s C x)⟩

def closedIso : Closed r s C ≃ Split r s C where
  toFun := toSplit r s C
  invFun := fromSplit r s C
  left_inv _ := rfl
  right_inv _ := rfl

lemma U_at (a : State r s C.val) (i j) :
    U r s C (i,j) (X r s C (i,j) a) =
      factor r (C.val i j) (loads a.1 i j) / adjust r s (C.val i j) := by
  simp only [U, X,cap,decode (hrow r s C)]

lemma V_at (a : State r s C.val) (i j) :
    V r s C (i,j) (Y r s C (i,j) a) = factor s (C.val i j) (loads a.2 j i) := by
  rw [V,Y,Nat.sub_sub_self (bcol r s C (i,j) a.2)]
  exact congrArg (factor s (C.val i j)) (decode (hcol r s C) a.2 j i)

lemma prob_prod (a : State r s C.val) :
    prob r s C a =
      ((∏ i, ∏ j, bin (C.val i j) (loads a.1 i j)) *
       (∏ i, ∏ j, bin (C.val i j) (loads a.2 j i))) / normJ r s ^ (2*n) := by
  rw [prob_eq, Nat.cast_mul,Nat.cast_pow, prod_comm (f:=fun i j => bin (C.val i j) (loads a.2 j i))]
  simp only [freq,Nat.cast_prod,cast_mult,loads,trans,normJ,bin]

lemma weight_prod (a : State r s C.val) :
    weight r s C a =
    ((∏ i, ∏ j, loc r (C.val i j) (loads a.1 i j) / adjust r s (C.val i j) *
         loc s (C.val i j) (loads a.2 j i))) / normJ r s ^ (2*n) := by
  rw [weight,prob_prod,Fintype.prod_prod_type]
  simp only [U_at,V_at,loc,prod_div_distrib,prod_mul_distrib]
  ring

lemma contr_ratio (x : Split r s C) :
    (G r s C).contribution (fromSplit r s C x).val =
      coeff r x.val.1.val * coeff s x.val.2.val / coeff (r+s) C.val := by
  let a := (fromSplit r s C x).val
  change weight r s C a / (∏ e, bin (q r s C e) (X r s C e a)) = _
  rw [weight_prod,Fintype.prod_prod_type,div_right_comm, ← prod_div_distrib,table_ratio]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [← prod_div_distrib]
  apply prod_congr rfl
  intro j _
  exact edge_hard (sumCell r s C x i j) (rowBound (x.val.1.property.1 i) j)
    (rowBound (x.val.2.property.1 i) j)

theorem ratio : (G r s C).hard = conv r s C / coeff (r+s) C.val := by
  rw [Net.hard, conv, sum_div]
  exact Fintype.sum_equiv (closedIso r s C).symm _ _ (fun x => (contr_ratio r s C x).symm) |>.symm

end Model

variable {n r s : ℕ}

theorem coefficient_of_hard (C : Table n (r+s)) (h : 1 ≤ (Model.G r s C).hard) :
    coeff (r+s) C.val ≤ conv r s C := by
  rw [Model.ratio] at h
  exact (one_le_div (coeff_pos _ _)).mp h

theorem conjecture28_of_hard (A : Sq n ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (h : ∀ C : Table n (r+s), 1 ≤ (Model.G r s C).hard) :
    F (r+s) A ≤ F r A * F s A :=
  F_le_mul_of_coeff A hA fun C => coefficient_of_hard C (h C)

end HKV

import Schrijver.Bits

/-! # Independent encoding by arcs with equal indegree and outdegree -/
noncomputable section
namespace Schrijver
open Real Finset
open scoped Classical

open Loop
variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (V × V)}

/-- An orientation as a set of ordered pairs. Incoming and outgoing arcs are counted separately. -/
structure EulerianArcs (G : SimpleGraph V) (T : Finset (V × V)) : Prop where
  support : ∀ i j, (i,j) ∈ T → G.Adj i j
  choice : ∀ i j, G.Adj i j → ((i,j) ∈ T ↔ (j,i) ∉ T)
  balance : ∀ i, (T.filter (fun e => e.1 = i)).card = (T.filter (fun e => e.2 = i)).card

def arcCount (G : SimpleGraph V) : ℕ :=
  (univ.filter (fun T : Finset (V × V) => EulerianArcs G T)).card

theorem incoming_card (hd : Directs G (rows T)) (i : V) :
    (T.filter (fun e => e.2 = i)).card = deg G i - (rows T i).card := by
  rw [deg,← card_sdiff_of_subset (hd.sub i)]
  refine card_bij' (fun e _ => e.1) (fun j _ => (j,i)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    obtain ⟨h,e⟩ := mem_filter.mp h
    change b = i at e
    subst b
    have ha := mem_rows.mpr h
    exact mem_sdiff.mpr ⟨mem_nbr.mpr (hd.adj ha).symm,hd.disjoint _ _ ha⟩
  · intro j h
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    exact mem_filter.mpr ⟨mem_rows.mp ((hd.reverse (mem_nbr.mp ha).symm).mpr hb),rfl⟩
  · rintro ⟨a,b⟩ h
    exact Prod.ext rfl (mem_filter.mp h).2.symm
  · intro _ _; rfl

theorem arcs_iff : EulerianArcs G T ↔ Directs G (rows T) ∧ Balanced G (rows T) := by
  constructor
  · intro h
    have hd : Directs G (rows T) := by
      constructor
      · intro i j
        simp only [mem_rows]
        exact ⟨fun e => or_iff_not_imp_right.mpr ((h.choice _ _ e).mpr),
          fun a => a.elim (h.support _ _) (fun hj => (h.support _ _ hj).symm)⟩
      · intro i j
        simp only [mem_rows]
        exact fun hij => (h.choice _ _ (h.support _ _ hij)).mp hij
    refine ⟨hd,?_⟩
    intro i
    have hh := h.balance i
    rw [row_count,incoming_card hd] at hh
    have hle : (rows T i).card ≤ deg G i := card_le_card (hd.sub i)
    omega
  · rintro ⟨hd,hb⟩
    refine ⟨fun _ _ h => hd.adj (mem_rows.mpr h),?_,?_⟩
    · intro i j he; simpa only [mem_rows] using hd.reverse he
    · intro i
      rw [row_count,incoming_card hd,← hb i]
      omega

theorem arcCount_eq (G : SimpleGraph V) : arcCount G = epsilon G := by
  let A := univ.filter (fun T : Finset (V × V) => EulerianArcs G T)
  have ha (T : Finset (V × V)) : T ∈ A ↔ Directs G (rows T) ∧ Balanced G (rows T) := by
    simp [A,arcs_iff]
  let e : (↥A) ≃ EO G := {
    toFun := fun t => ⟨rows t.val,(ha _).mp t.property⟩
    invFun := fun p => ⟨bits p.val,(ha _).mpr (by rw [rows_bits]; exact p.property)⟩
    left_inv := fun t => Subtype.ext (bits_rows _)
    right_inv := fun p => Subtype.ext (rows_bits _)
  }
  rw [epsilon,← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

end Schrijver

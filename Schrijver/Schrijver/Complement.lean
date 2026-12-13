import Schrijver.Stars

/-! # Completing orientations with a fixed balanced complement -/
noncomputable section
namespace Schrijver.Triangle
open Real Finset
open scoped Classical

variable {V : Type} [Fintype V] {a b c i j : V} {d : ℕ}

variable {H : SimpleGraph V}

def Extends (q : EO Hᶜ) (p : Tour V) := ∀ i, q.val i ⊆ p.val i

theorem add_deg (H : SimpleGraph V) (i : V) :
    deg H i + deg Hᶜ i = deg (⊤ : SimpleGraph V) i := by
  have hn : nbr H i ∪ nbr Hᶜ i = nbr (⊤ : SimpleGraph V) i := by
    ext j
    simp only [mem_union,mem_nbr,SimpleGraph.compl_adj,SimpleGraph.top_adj]
    exact ⟨fun h => h.elim (fun e => e.ne) And.left,fun h => (em (H.Adj i j)).imp_right (And.intro h)⟩
  have hd : Disjoint (nbr H i) (nbr Hᶜ i) := disjoint_left.mpr
    (fun _ hi hj => (mem_nbr.mp hj).2 (mem_nbr.mp hi))
  unfold deg
  rw [← hn,card_union_of_disjoint hd]

theorem disj (x : EO H) (q : EO Hᶜ) (i : V) : Disjoint (x.val i) (q.val i) :=
  disjoint_left.mpr (fun _ hi hj => (q.property.1.adj hj).2 (x.property.1.adj hi))

def fill (x : EO H) (q : EO Hᶜ) : Tour V := by
  refine ⟨fun i => x.val i ∪ q.val i,⟨?_,?_⟩,?_⟩
  · intro i j
    simp only [SimpleGraph.top_adj,mem_union]
    have h1 := x.property.1.cover i j
    have h2 := q.property.1.cover i j
    rw [SimpleGraph.compl_adj] at h2
    have h3 : H.Adj i j → i ≠ j := fun e => e.ne
    tauto
  · intro i j hi hj
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact x.property.1.disjoint i j hi hj
    · exact (q.property.1.adj hj).2 (x.property.1.adj hi).symm
    · exact (q.property.1.adj hi).2 (x.property.1.adj hj).symm
    · exact q.property.1.disjoint i j hi hj
  · intro i
    rw [card_union_of_disjoint (disj _ _ _),Nat.mul_add,x.property.2,q.property.2,add_deg]

@[simp] theorem fill_val (x : EO H) (q : EO Hᶜ) (i : V) :
    (fill x q).val i = x.val i ∪ q.val i := rfl

theorem fill_extends (x : EO H) (q : EO Hᶜ) : Extends q (fill x q) := fun _ => subset_union_right

theorem reverse_limit {q : EO Hᶜ} {p : Tour V} (h : Extends q p)
    (hi : j ∈ p.val i \ q.val i) : H.Adj i j := by
  obtain ⟨hp,hq⟩ := mem_sdiff.mp hi
  by_contra hn
  have he : Hᶜ.Adj i j := ⟨(p.property.1.adj hp).ne,hn⟩
  exact p.property.1.disjoint i j hp (h j (((q.property.1.cover i j).mp he).resolve_left hq))

def restrict {q : EO Hᶜ} {p : Tour V} (h : Extends q p) : EO H := by
  refine ⟨fun i => p.val i \ q.val i,⟨?_,?_⟩,?_⟩
  · intro i j
    constructor
    · intro he
      rcases (p.property.1.cover i j).mp ((SimpleGraph.top_adj i j).mpr he.ne) with hi|hj
      · exact Or.inl (mem_sdiff.mpr ⟨hi,fun hq => (q.property.1.adj hq).2 he⟩)
      · exact Or.inr (mem_sdiff.mpr ⟨hj,fun hq => (q.property.1.adj hq).2 he.symm⟩)
    · exact fun hh => hh.elim (reverse_limit h) (fun hi => (reverse_limit h hi).symm)
  · exact fun i j hi hj => p.property.1.disjoint _ _ (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1
  · intro i
    rw [card_sdiff_of_subset (h i),Nat.mul_sub,p.property.2,q.property.2,← add_deg H,
      Nat.add_sub_cancel]

theorem count_fill (q : EO Hᶜ) :
    (univ.filter (Extends q)).card = epsilon H := by
  rw [epsilon_card,← card_univ]
  symm
  refine card_bij (fun x _ => fill x q) (fun x _ => mem_filter.mpr
    ⟨mem_univ _,fill_extends x q⟩) ?_ ?_
  · intro x _ y _ he
    apply Subtype.ext
    funext i
    have hh := congrArg (fun p : Tour V => p.val i \ q.val i) he
    change (x.val i ∪ q.val i) \ q.val i = (y.val i ∪ q.val i) \ q.val i at hh
    simpa [union_sdiff_right,sdiff_eq_self_of_disjoint (disj x q i),
      sdiff_eq_self_of_disjoint (disj y q i)] using hh
  · intro p hp
    have h := (mem_filter.mp hp).2
    refine ⟨restrict h,mem_univ _,Subtype.ext ?_⟩
    funext i
    exact sdiff_union_of_subset (h i)

end Schrijver.Triangle

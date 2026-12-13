import Schrijver.Model

/-! Restricting orientations along a union of components and transporting
them along graph isomorphisms. -/
noncomputable section
open Finset
open scoped Classical
namespace Schrijver

variable {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}

structure Inclusion (H : SimpleGraph W) (G : SimpleGraph V) where
  f : W → V
  inj : Function.Injective f
  adj : ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j)
  closed : ∀ i j, G.Adj (f i) j → ∃ t, f t = j

namespace Inclusion
variable (e : Inclusion H G)

def pre (s : Finset V) : Finset W := univ.filter fun w => e.f w ∈ s
omit [Fintype V] in
@[simp] theorem mem_pre (s : Finset V) (w : W) : w ∈ e.pre s ↔ e.f w ∈ s := by
  simp [pre]

theorem image_pre (i : W) (s : Finset V) (hs : s ⊆ nbr G (e.f i)) :
    (e.pre s).image e.f = s := by
  ext j
  simp only [mem_image, mem_pre]
  constructor
  · rintro ⟨w,h,rfl⟩
    exact h
  · intro h
    obtain ⟨w,rfl⟩ := e.closed _ _ (mem_nbr.mp (hs h))
    exact ⟨w,h,rfl⟩

theorem card_pre (i : W) (s : Finset V) (hs : s ⊆ nbr G (e.f i)) :
    (e.pre s).card = s.card := by
  rw [← card_image_of_injective _ e.inj,e.image_pre i s hs]

theorem deg_eq (i : W) : deg H i = deg G (e.f i) := by
  have he : nbr H i = e.pre (nbr G (e.f i)) := by
    ext j; simp only [mem_pre,mem_nbr,e.adj]
  rw [deg, deg, he]
  exact e.card_pre i _ (Subset.refl _)

def restrict (u : EO G) : EO H := by
  refine ⟨fun w => e.pre (u.val (e.f w)), ⟨?_,?_⟩,?_⟩
  · intro i j; rw [e.adj, mem_pre, mem_pre, u.property.1.cover]
  · intro i j; rw [mem_pre, mem_pre]; exact u.property.1.disjoint _ _
  · intro i
    rw [e.card_pre i _ (u.property.1.sub _),u.property.2,e.deg_eq]

@[simp] theorem mem_restrict (u : EO G) (i j : W) :
    j ∈ (e.restrict u).val i ↔ e.f j ∈ u.val (e.f i) := e.mem_pre _ _

theorem row_eq {u v : EO G} (hu : e.restrict u = e.restrict v) (i : W) :
    u.val (e.f i) = v.val (e.f i) := by
  have he (p : EO G) : ((e.restrict p).val i).image e.f = p.val (e.f i) :=
    e.image_pre i _ (p.property.1.sub _)
  rw [← he u,← he v, hu]

theorem injective (h : Function.Surjective e.f) : Function.Injective e.restrict := by
  intro u v he
  apply Subtype.ext
  funext i
  obtain ⟨j,rfl⟩ := h i
  exact e.row_eq he j
end Inclusion

def ofEquiv (f : W ≃ V) (h : ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j)) :
    Inclusion H G :=
  ⟨f, f.injective, h, fun _ j _ => f.surjective j⟩

theorem epsilon_congr (f : W ≃ V)
    (h : ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j)) : epsilon H = epsilon G := by
  have h' : ∀ i j, G.Adj i j ↔ H.Adj (f.symm i) (f.symm j) := by
    intro i j; rw [h]; simp
  rw [epsilon_card,epsilon_card]
  exact le_antisymm
    (Fintype.card_le_of_injective _ ((ofEquiv f.symm h').injective f.symm.surjective))
    (Fintype.card_le_of_injective _ ((ofEquiv f h).injective f.surjective))

theorem complete_eq (V : Type) [Fintype V] :
    epsilon (⊤ : SimpleGraph V) = tournament (Fintype.card V) := by
  exact epsilon_congr (Fintype.equivFin V) (G := K _) (by
    intro i j; simp [K, SimpleGraph.top_adj])

theorem epsilon_empty (V : Type) [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    epsilon G = 1 := by
  let u : EO G := ⟨fun _ => ∅, ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩,
    fun i => isEmptyElim i⟩
  rw [epsilon_card, Fintype.card_eq_one_iff]
  exact ⟨u, fun x => Subtype.ext (funext fun i => isEmptyElim i)⟩

theorem sharp_complete (V : Type) [Fintype V] : Sharp (⊤ : SimpleGraph V) := by
  have ht : (epsilon (⊤ : SimpleGraph V) : ℝ) = target (⊤ : SimpleGraph V) := by
    cases isEmpty_or_nonempty V with
    | inl h => simp [epsilon_empty, target]
    | inr h =>
      have hn : 0 < Fintype.card V := Fintype.card_pos
      have hp := factor_pow (Fintype.card V - 1)
      rw [Nat.sub_add_cancel hn] at hp
      rw [complete_eq]
      simpa only [target, deg_complete, prod_const, card_univ] using hp.symm
  exact ⟨ht.le, iff_of_true ht (fun i j _ => (SimpleGraph.top_adj i j).2)⟩

end Schrijver

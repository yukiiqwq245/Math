import Schrijver.EdgeEnds

/-! # Splitting the sum according to the colour of one edge -/
noncomputable section
namespace Schrijver.Network
open Real Finset Port
open scoped Classical

variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
  {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}


namespace Paired
variable (h : Paired p E)
include h

theorem class_of_pair (hb : b ∈ E) {T : Finset A} (ht : T ∈ classes E p) :
    b ∈ T ↔ pair p b ⊆ T := by
  have := h.ne _ hb
  exact ⟨fun h1 => insert_subset h1 (singleton_subset_iff.mpr (((mem_classes.mp ht).2 b).mpr h1)),
    fun h1 => h1 (by simp [pair])⟩

theorem omit_class (hb : b ∈ E) :
    (classes E p).filter (fun T => b ∉ T) = classes (rest p E b) p := by
  have := h.ne _ hb
  ext T
  rw [mem_filter,mem_classes,mem_classes]
  refine ⟨fun ⟨⟨hs,ht⟩,hn⟩ => ⟨fun a ha => mem_sdiff.mpr ⟨hs ha,?_⟩,ht⟩,
    fun ⟨hs,ht⟩ => ⟨⟨hs.trans sdiff_subset,ht⟩,fun h' => (mem_sdiff.mp (hs h')).2 (by simp [pair])⟩⟩
  simp only [pair,mem_insert,mem_singleton]
  rintro (rfl|rfl)
  · exact hn ha
  · exact hn ((ht _).mp ha)

theorem with_class (hb : b ∈ E) (f : Finset A → ℝ) :
    (∑ T ∈ (classes E p).filter (fun T => b ∈ T), f T) =
      ∑ T ∈ classes (rest p E b) p, f (T ∪ pair p b) := by
  symm
  apply sum_bij' (fun T _ => T ∪ pair p b) (fun T _ => T \ pair p b)
  · intro T ht
    obtain ⟨hs,ht⟩ := mem_classes.mp ht
    exact mem_filter.mpr ⟨mem_classes.mpr ⟨union_subset (hs.trans sdiff_subset) (h.part hb),
      ht.union (h.stable_pair b)⟩,by simp [pair]⟩
  · intro T ht
    obtain ⟨hs,_⟩ := mem_filter.mp ht
    obtain ⟨hs,ht⟩ := mem_classes.mp hs
    exact mem_classes.mpr ⟨sdiff_subset_sdiff hs le_rfl,ht.diff (h.stable_pair b)⟩
  · intro T ht
    have hd : Disjoint T (pair p b) := sdiff_disjoint.mono_left (mem_classes.mp ht).1
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun hh => hh.1.resolve_right hh.2, fun hx => ⟨.inl hx,disjoint_left.mp hd hx⟩⟩
  · intro T ht
    obtain ⟨hu,hb'⟩ := mem_filter.mp ht
    exact sdiff_union_of_subset ((h.class_of_pair hb hu).mp hb')
  · intro T _
    rfl

omit [Fintype V] in
theorem remove_occ (hb : b ∈ E) (ht : T ∈ classes (rest p E b) p) (g : A → V) :
    occ g (T ∪ pair p b) = occ g T + marks (g b) (g (p b)) := by
  funext i
  exact (occ_union g (sdiff_disjoint.mono_left (mem_classes.mp ht).1) i).trans
    (congrArg (occ g T i + ·) (h.occ_pair hb g i))

theorem split_mass (hb : b ∈ E) (g : A → V) (c : V → ℕ) :
    mass g c p E = mass g c p (rest p E b) +
      source g c p (rest p E b) (g b) (g (p b)) := by
  rw [mass,← sum_filter_add_sum_filter_not (classes E p) (fun T => b ∈ T),add_comm,
    h.omit_class hb,h.with_class hb,mass,source]
  congr 1
  exact sum_congr rfl fun T ht => by rw [h.remove_occ hb ht]

end Paired

end Schrijver.Network

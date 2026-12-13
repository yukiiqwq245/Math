import Schrijver.CutFibre

/-! # Complement symmetry on the full set of available flags -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
  {X Y : Row V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
  {m : Sys V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}

theorem resp_row (hx : Allowed G S X) (hd : D ⊆ Subdivision.boundary G S) (i : V) :
    (X i ∪ rows D i).card = (X i).card + (rows D i).card := by
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun j hj hh =>
    disjoint_left.mp (apart hx hd) (mem_bits.mpr hj) (mem_rows.mp hh)

theorem same_counts (hd : D ⊆ Subdivision.boundary G S) (hk : K ⊆ Subdivision.boundary G S)
    (hh : ∀ i, (rows D i).card = (rows K i).card) :
    response G S D = response G S K := by
  apply sum_congr rfl
  intro X hx
  apply prod_congr rfl
  intro i _
  rw [resp_row (mem_codes.mp hx) hd,resp_row (mem_codes.mp hx) hk,hh]

def opposite (G : SimpleGraph V) (S : Finset V) (X : Row V) := fun i => near G S i \ X i

theorem opp_code (hx : X ∈ codes G S) : opposite G S X ∈ codes G S :=
  mem_codes.mpr ((near_code G S).diff (mem_codes.mp hx))

theorem opp_twice (hx : X ∈ codes G S) : opposite G S (opposite G S X) = X := by
  funext i
  ext j
  have hh : j ∈ X i → j ∈ near G S i := fun a => (mem_codes.mp hx).sub i a
  simp only [opposite,mem_sdiff]
  tauto

theorem opp_weight (hx : X ∈ codes G S) (hd : D ⊆ Subdivision.boundary G S) :
    weight G (fun i => X i ∪ rows D i) =
      weight G (fun i => opposite G S X i ∪ rows (Subdivision.boundary G S \ D) i) := by
  apply prod_congr rfl
  intro i _
  rw [resp_row (mem_codes.mp hx) hd,resp_row (mem_codes.mp (opp_code hx)) sdiff_subset]
  have ht : rows (Subdivision.boundary G S \ D) i = rows (Subdivision.boundary G S) i \ rows D i := by
    ext j; simp
  have hs : rows D i ⊆ rows (Subdivision.boundary G S) i := by
    intro j hj; exact mem_rows.mpr (hd (mem_rows.mp hj))
  rw [opposite,ht,card_sdiff_of_subset ((mem_codes.mp hx).sub i),card_sdiff_of_subset hs]
  by_cases hi : i ∈ S
  · have ha := (boundary_frame G S).filled i hi
    rw [occ_eq,size] at ha
    have hb := card_le_card ((mem_codes.mp hx).sub i)
    have hc := card_le_card hs
    rw [mu,mu,show deg G i - ((X i).card + (rows D i).card) = _ from
      (show deg G i - ((X i).card + (rows D i).card) =
      ((near G S i).card-(X i).card + ((rows (Subdivision.boundary G S) i).card - (rows D i).card)) by omega),
      show deg G i - ((near G S i).card-(X i).card +
        ((rows (Subdivision.boundary G S) i).card-(rows D i).card)) = (X i).card+(rows D i).card by omega,
      mul_comm]
  · have hz : rows (Subdivision.boundary G S) i = ∅ := by ext j; simp [hi]
    have hh : near G S i = ∅ := by simp [near,hi]
    have h1 : rows D i = ∅ := Subset.antisymm (hz ▸ hs) (empty_subset _)
    have h2 : X i = ∅ := Subset.antisymm (hh ▸ (mem_codes.mp hx).sub i) (empty_subset _)
    simp [hz,hh,h1,h2]

theorem opp_response (hd : D ⊆ Subdivision.boundary G S) :
    response G S D = response G S (Subdivision.boundary G S \ D) :=
  sum_bij' (fun X _ => opposite G S X) (fun X _ => opposite G S X)
    (fun _ h => opp_code h) (fun _ h => opp_code h)
    (fun _ h => opp_twice h) (fun _ h => opp_twice h) (fun _ h => opp_weight h hd)

end Schrijver.Cutset

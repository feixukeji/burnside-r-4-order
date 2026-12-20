import ReadNames

namespace Br4.Witness
open Burnside Subgroup Finset
variable {r s n : ℕ} {o i : Fin s}
set_option maxHeartbeats 700000

/-- Independent readings on an arbitrary specified subgroup, for use
also when the subgroup is a kernel of already used tests. -/
theorem separated {I : Type} [Fintype I] [DecidableEq I] (p : I → Setup s r)
    (S : Subgroup (Engel.Q s (r+1))) (le : S ≤ layer s (r+1))
    (hit : ∀ i : I, ∃ z ∈ S, ∀ j, (p j).observe z = if i=j then 1 else 0) :
    2^Nat.card I ≤ Nat.card S := by
  let f : S →* Coordinates I 2 := {
    toFun := fun u i => (p i).read S le u
    map_one' := funext fun i => map_one ((p i).read S le)
    map_mul' := fun u v => funext fun i => map_mul ((p i).read S le) u v }
  have gen (i : I) : unitVector i ∈ f.range := by
    obtain ⟨z,hz,a⟩ := hit i
    refine ⟨⟨z,hz⟩,?_⟩
    funext j
    change Multiplicative.ofAdd ((p j).observe z) = _
    rw [a,unitVector]
    split <;> rfl
  have onto : Function.Surjective f := by
    intro y
    let g := Burnside.combine (unitVector (m:=2) (ι:=I)) (fun i => coords_exponent _)
    have eq : g = MonoidHom.id _ := by
      apply units_ext;intro i;exact combine_unit _ _ _
    change y ∈ f.range
    suffices g y ∈ f.range by rw [eq] at this;exact this
    change (∏ i, (unitVector (m:=2) i) ^ (Multiplicative.toAdd (y i)).val) ∈ f.range
    exact f.range.prod_mem (fun i _ => f.range.pow_mem (gen _) _)
  rw [←coordinates_card]
  exact Nat.card_le_card_of_surjective f onto

lemma two_first (ne : i ≠ o) :
    ∃ t, (o::i::t).Perm (List.finRange s) := by
  refine ⟨((List.finRange s).erase o).erase i,?_⟩
  rw [List.cons_perm_iff_perm_erase,List.cons_perm_iff_perm_erase]
  exact ⟨List.mem_finRange _,(List.mem_erase_of_ne ne).mpr (List.mem_finRange _),List.Perm.refl _⟩

lemma vertex_word (hs : 2 ≤ s) (i : Fin s) :
    ∃ j t, (i::j::t).Perm (List.finRange s) := by
  have h := List.perm_cons_erase (List.mem_finRange i)
  cases w : (List.finRange s).erase i with
  | nil =>
    rw [w] at h
    have e := h.length_eq
    simp at e
    omega
  | cons j t =>
    rw [w] at h
    exact ⟨_,_,h.symm⟩

lemma edge_word (hs : 3 ≤ s) (ne : i ≠ o) :
    ∃ a t, (o::i::a::t).Perm (List.finRange s) := by
  obtain ⟨t,p⟩ := two_first ne
  cases t with
  | nil =>
    have h := Engel.len p
    simp at h
    omega
  | cons a t => exact ⟨_,_,p⟩

lemma in_layer (s n : ℕ) : Engel.portion s n ≤ layer s n := by
  rintro _ ⟨⟨v,_,rfl⟩,_⟩
  exact v.property

lemma in_portion (a b c : Fin s) (t : List (Fin s)) (h : Engel.covers (b::c::a::t))
    (eq : 3+t.length=n) : Engel.value n a b c t ∈ Engel.portion s n := by
  subst n
  have j : Engel.item a b c t ∈ joint s := by
    intro k hk
    have hz := Engel.erased_item a b c t ⟨k,hk⟩
    rw [if_pos (h _)] at hz
    exact hz
  refine ⟨?_,mem_map_of_mem _ (Engel.item_in a b c t)⟩
  rw [←cut_image]
  exact mem_map_of_mem _ (show Engel.item a b c t ∈ cut s _ from ⟨j,Engel.item_mem _ _ _ _⟩)

theorem vertices (s : ℕ) (hs : 2 ≤ s) : 2^s ≤ Nat.card (Engel.portion s (s+1)) := by
  have h : 2^Nat.card (Fin s) ≤ Nat.card (Engel.portion s (s+1)) := by
    apply separated allLive _ (in_layer _ _)
    intro i
    obtain ⟨j,t,p⟩ := vertex_word hs i
    have l := Engel.len p
    simp only [List.length_cons] at l
    have c : Engel.covers (i::j::i::t) := by
      intro k
      have h := p.mem_iff.mpr (List.mem_finRange k)
      simp only [List.mem_cons] at h ⊢
      tauto
    exact ⟨_,in_portion _ _ _ t c (by omega),fun k => vertex_read k _ _ _ p⟩
  simpa only [Nat.card_fin] using h

theorem edges (s : ℕ) (hs : 3 ≤ s) : 2^(s-1) ≤ Nat.card (Engel.portion s s) := by
  obtain _|r := s
  · omega
  letI : NeZero r := ⟨by omega⟩
  let o := (0 : Fin (r+1))
  let J := (univ : Finset (Fin (r+1))).erase o
  have z : Nat.card ↥J = r+1-1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,card_erase_of_mem (mem_univ o),
      card_univ,Fintype.card_fin]
  rw [←z]
  apply separated (fun k : ↥J => Witness.pure k.val) _ (in_layer _ _)
  intro i
  obtain ⟨a,t,p⟩ := edge_word hs (mem_erase.mp i.property).1
  have l := Engel.len p
  simp only [List.length_cons] at l
  refine ⟨_,in_portion a o i.val t (fun j => p.mem_iff.mpr (List.mem_finRange j)) (by omega),?_⟩
  intro j
  rw [edge_read _ _ _ _ _ (mem_erase.mp j.property).1.symm p]
  simp only [Subtype.val_inj]

end Br4.Witness

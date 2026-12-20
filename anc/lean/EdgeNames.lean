import MoveTail

/-! The two canonical families for Proposition 12. The edge family is
a star about an arbitrary base vertex. The second family has one name
per generator. The indices n below are zero based. -/
namespace Br4.Engel
open Burnside Subgroup Finset
noncomputable section
variable {r n : ℕ} {o i a b c : Fin r} {s t : W r}

def count (r n : ℕ) := (if n=r then r-1 else 0) + (if n=r+1 then r else 0)
def indices (o : Fin r) (n : ℕ) : Finset (Fin r) :=
  if n=r then univ.erase o else if n=r+1 then univ else ∅

theorem count_indices (o : Fin r) (n : ℕ) : Nat.card ↥(indices o n) = count r n := by
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  unfold indices count
  split_ifs <;> first | omega | simp

def edge (o i : Fin r) (n : ℕ) (z : Q r n) :=
  n=r ∧ i ≠ o ∧ ∃ a t, (o::i::a::t).Perm (List.finRange r) ∧ z = value n a o i t

def vertex (i : Fin r) (n : ℕ) (z : Q r n) :=
  n=r+1 ∧ ∃ c t, (i::c::t).Perm (List.finRange r) ∧ z = value n i i c t

def spec (o i : Fin r) (n : ℕ) (z : Q r n) := edge o i n z ∨ vertex i n z

lemma len {l : W r} (h : l.Perm (List.finRange r)) : l.length = r :=
  h.length_eq.trans List.length_finRange

lemma unique_spec (hr : 5 ≤ r) {u v : Q r n} (p : spec o i n u) (q : spec o i n v) :
    u=v := by
  rcases p with ⟨hn,_,a,t,h,rfl⟩|⟨hn,c,t,h,rfl⟩ <;>
    rcases q with ⟨hn',_,b,s,h',rfl⟩|⟨hn',d,s,h',rfl⟩
  · have l := len h
    simp only [List.length_cons] at l
    exact move_first o i (h.trans h'.symm).cons_inv.cons_inv (by omega)
  · omega
  · omega
  · have l := len h
    simp only [List.length_cons] at l
    exact move_last i (h.trans h'.symm).cons_inv (by omega) (by omega)

open Classical in
def name (o : Fin r) (n : ℕ) (i : ↥(indices o n)) : Q r n :=
  if h : ∃ v, spec o i.val n v then Classical.choose h else 1

def names (o : Fin r) (n : ℕ) := closure (Set.range (name o n))

lemma named_mem (hr : 5 ≤ r) {z : Q r n} (h : spec o i n z) : z ∈ names o n := by
  have m : i ∈ indices o n := by
    rcases h with ⟨h,k,_⟩|⟨h,_⟩
    · simp [indices,h,k]
    · simp [indices,h]
  apply Subgroup.subset_closure
  refine ⟨⟨i,m⟩,?_⟩
  unfold name
  rw [dif_pos (show ∃ v, spec o i n v from ⟨z,h⟩)]
  exact unique_spec hr (Classical.choose_spec _) h

lemma named_in (i : ↥(indices o n)) :
    name o n i ∈ layer r n ∧ name o n i ^ 2 = 1 := by
  unfold name
  split
  · rename_i h
    suffices ∀ z, spec o i.val n z → z ∈ layer r n ∧ z^2=1 from
      this _ (Classical.choose_spec h)
    have one (a b c : Fin r) (t : W r) (he : 3+t.length=n) :
        value n a b c t ∈ layer r n ∧ value n a b c t ^ 2 = 1 := by
      subst n
      exact ⟨mem_map_of_mem _ (item_mem _ _ _ _),(pow_two _).trans (value_exp _ _ _ rfl)⟩
    rintro z (⟨hn,_,a,t,h,rfl⟩|⟨hn,c,t,h,rfl⟩) <;> apply one <;>
      have l := len h <;> simp only [List.length_cons] at l <;> omega
  · simp

theorem names_bound (o : Fin r) (n : ℕ) : Nat.card (names o n) ≤ 2^count r n := by
  have sub : names o n ≤ layer r n := by
    rw [names,closure_le]
    rintro _ ⟨i,rfl⟩;exact (named_in i).1
  let S := names o n
  letI : CommGroup S := {S.toGroup with
    mul_comm := fun u v => Subtype.ext (congrArg (fun y : layer r n => y.val) (layer_comm r n
      ⟨_,sub u.property⟩ ⟨_,sub v.property⟩))}
  let f : ↥(indices o n) → S := fun i => ⟨name o n i,subset_closure (Set.mem_range_self i)⟩
  have exp (i) : f i ^ 2 = 1 := Subtype.ext (by
    change name o n i ^ 2 = 1
    exact (named_in i).2)
  have gen : closure (Set.range f) = ⊤ := by
    let T := closure (Set.range f)
    have le : S ≤ T.map S.subtype := by
      change closure (Set.range (name o n)) ≤ _
      rw [closure_le]
      rintro _ ⟨i,rfl⟩
      exact ⟨f i,subset_closure (Set.mem_range_self _),rfl⟩
    rw [eq_top_iff]
    intro v _
    obtain ⟨w,hw,h⟩ := le v.property
    exact (show w=v from Subtype.ext h) ▸ hw
  rw [←count_indices o n]
  exact comm_card_bound f exp gen

end
end Br4.Engel

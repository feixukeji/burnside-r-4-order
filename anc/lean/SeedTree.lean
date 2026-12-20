import SeedDepth
import ReadBundles

/-! Jacobi with an arbitrary bracket tree in the right argument,
and the resulting normal form modulo the next group layer. -/
namespace Br4.Cyclic
open Burnside Subgroup Finset Marks
variable {r : ℕ} {S : Subgroup (B r)}
set_option maxHeartbeats 1400000

lemma Tree.weight (t : Tree r) :
    ∃ k, t.word.length=k+1 ∧ t.eval∈L (B r) k := by
  induction t with
  | leaf i => exact ⟨0,rfl,all_zero _⟩
  | node a b h g =>
    obtain ⟨m,k,u⟩ := h;obtain ⟨n,z,v⟩ := g
    exact ⟨_,by rw [Tree.word,List.length_append,k,z];omega,br_weight u v⟩

lemma Tree.right (t : Tree r) {v : B r} {i : ℕ} (hv : v∈L (B r) i) (w : List (Fin r))
    (deep : L (B r) (i+t.word.length+w.length+1) ≤ S)
    (gen : ∀ l : List (Fin r), l.Perm t.word → act x v (l++w)∈S) :
    act x (bracket v t.eval) w ∈ S := by
  induction t generalizing v i w with
  | leaf j => exact gen [j] (.refl _)
  | node a b ha hb =>
    obtain ⟨m,am,u⟩ := a.weight
    obtain ⟨n,bn,z⟩ := b.weight
    rw [Tree.word,List.length_append,am,bn] at deep
    have left : act x (bracket (bracket v a.eval) b.eval) w ∈ S := by
      apply hb (br_weight hv u) w
      · rw [bn];convert deep using 2;omega
      intro t q
      apply ha hv (t++w)
      · rw [List.length_append,q.length_eq,am,bn];convert deep using 2;omega
      intro s p
      rw [←List.append_assoc]
      exact gen (s++t) (p.append q)
    have right : act x (bracket (bracket v b.eval) a.eval) w ∈ S := by
      apply ha (br_weight hv z) w
      · rw [am];convert deep using 2;omega
      intro t q
      apply hb hv (t++w)
      · rw [List.length_append,q.length_eq,am,bn];convert deep using 2;omega
      intro s p
      rw [←List.append_assoc]
      exact gen (s++t) ((p.append q).trans List.perm_append_comm)
    have le : L (B r) (i+m+n+3+w.length) ≤ S := by convert deep using 2;omega
    exact transport le (by rw [map_mul];exact (Marks.jacobi_tail (law r) hv u z x w).symm)
      (S.mul_mem left right)

lemma Tree.expand (t : Tree r) (w : List (Fin r))
    (deep : L (B r) (t.word.length+w.length) ≤ S)
    (gen : ∀ a l, (a::l).Perm (t.word++w) → act x (x a) l∈S) :
    act x t.eval w ∈ S := by
  induction t generalizing w with
  | leaf i => exact gen i w (.refl _)
  | node a b ha _ =>
    obtain ⟨m,am,u⟩ := a.weight
    rw [Tree.word,List.length_append] at deep
    apply b.right u w
    · convert deep using 2;omega
    intro t q
    apply ha (t++w)
    · rw [List.length_append,q.length_eq,←Nat.add_assoc]
      exact deep
    intro i l p
    rw [←List.append_assoc] at p
    exact gen i l (p.trans ((q.append_left _).append_right _))

lemma depth_length {C : Finset (Fin r)} (c : C.card=3) (t : Tree r)
    (k : 5≤t.cost C) (full : univ ⊆ t.word.toFinset) : r+2 ≤ t.word.length := by
  have sub : univ \ C ⊆ (t.word.filter (fun j => !decide (j∈C))).toFinset := by
    intro j m
    obtain ⟨m,g⟩ := mem_sdiff.mp m
    have v := List.mem_toFinset.mp (full m)
    simp [v,g]
  have b := (card_le_card sub).trans (List.toFinset_card_le _)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,c] at b
  have cut (s : List (Fin r)) : (s.filter (fun j => decide (j∈C))).length +
      (s.filter (fun j => !decide (j∈C))).length=s.length := by
    induction s with
    | nil => rfl
    | cons i s ih => by_cases m : i∈C <;> simp [m] <;> omega
  have d := cut t.word
  unfold Tree.cost at k
  omega

lemma step_five {C : Finset (Fin r)} (c : C.card=3) :
    depth C univ 5 ≤ L (B r) (r+1) := by
  rw [depth,closure_le]
  rintro _ ⟨t,h,u,rfl⟩
  obtain ⟨_,e,m⟩ := t.weight
  have := depth_length c t h u
  exact down m (by omega)

end Br4.Cyclic

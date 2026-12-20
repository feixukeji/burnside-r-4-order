import DifferenceRead

/-! The actor split of an invisible vector vanishes even before
the full cubic is imposed. For odd source actor count we use the
sum of all splits instead of a comparison test. -/
namespace Br4.LV
open Submodule Compare
noncomputable section
variable {I : Type} [DecidableEq I] {l w : List I} {x y : I} {u : V I}
set_option maxHeartbeats 1100000

lemma rel_cases (m : u ∈ rel l) : u ∈ plus l ∨ u + cubic l ∈ plus l := by
  have g : rel l ≤ plus l ⊔ span F {cubic l} :=
    rel_of_plus le_sup_left (mem_sup_right (subset_span (Set.mem_singleton _)))
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp (g m)
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hb
  rcases cases₂ c with rfl|rfl
  · rw [zero_smul,add_zero];exact .inl ha
  · rw [one_smul,_root_.add_assoc,two,add_zero];exact .inr ha

lemma kill_rel (m : u ∈ rel l) (h : cubic l ∈ plus l) : u ∈ plus l :=
  rel_of_plus le_rfl h m

lemma odd_read (nd : l.Nodup) (big : 3 ≤ l.length) (odd : l.length%2=1)
    (m : u ∈ rel l) (b : Compare.B l u=0) : u ∈ plus l := by
  rcases rel_cases m with k|k
  · exact k
  have z := (plus_zero nd big k).1
  rw [map_add,b,zero_add,(same_order nd big).1,bVal,if_pos odd] at z
  exact absurd z one_ne_zero

lemma Insertion.odd_split (h : Insertion x y l) (m : u ∈ Q l)
    (big : 2 ≤ l.length) (odd : (l.length+1)%2=1) :
    phi x y u ∈ plus (y::l) := by
  let o := l.erase x
  have q : (x::y::o).Perm (y::l) :=
    (List.Perm.swap _ _ _).trans ((List.perm_cons_erase h.old).symm.cons _)
  have a : TwoNew x y o := ⟨q.nodup_iff.mpr h.pair.nd⟩
  have ne : o ≠ [] := by
    have g := q.length_eq;intro e;rw [e] at g;simp at g;omega
  have p : (o++[x,y]).Perm (y::l) := List.perm_append_comm.trans q
  have g := split_vanish h m
  have e := (on_Q h.pair.nd (rel_Q h.pair.nd g) p).1
  have adj := h.j_adj (Q_sub _ m)
  rw [←adj_perm _ _ q] at adj
  have z := (on_split a ne (show phi x y u ∈ splitSpace x y _ from
    mem_map_of_mem adj)).1
  exact odd_read h.pair.nd (by simp;omega) odd g (e.trans z)

lemma Insertion.same_split (h : Insertion x y l) (m : u ∈ Q l) {z : I} (mem : z ∈ l) :
    phi x y u + phi z y u ∈ plus (y::l) := by
  by_cases e : x=z
  · subst z;rw [two];exact zero_mem _
  exact Pair.swap_split ⟨h.nd,h.old,mem,e⟩ m h.fresh

lemma Insertion.even_split (h : Insertion x y l) (m : u ∈ Q l) (big : 3 ≤ l.length)
    (odd : l.length%2=1) : phi x y u ∈ plus (y::l) := by
  let M := plus (y::l)
  have e := sum_splits h.nd h.fresh (Q_sub _ m)
  let r := M.mkQ (phi x y u)
  have k (i : I) (hi : i∈l) : M.mkQ (phi i y u) = r := by
    apply Eq.symm
    apply (add_zero_iff _ _).mp
    unfold r
    rw [←map_add,mkQ_apply,Quotient.mk_eq_zero]
    exact h.same_split m hi
  have a : M.mkQ ((l.map (fun i => phi i y u)).sum) = 0 := by
    rw [e,mkQ_apply,Quotient.mk_eq_zero]
    exact outside_plus h.nd big m h.fresh
  rw [map_list_sum,List.map_map,Function.comp_def,List.map_congr_left (g:=fun _ => r) k,
    List.map_const',List.sum_replicate] at a
  obtain ⟨n,g⟩ := Nat.odd_iff.mpr odd
  rw [g,add_smul,one_smul,mul_smul,add_comm] at a
  rw [two_smul,two,add_zero] at a
  exact (Quotient.mk_eq_zero M).mp a

theorem split_plus (h : Insertion x y l) (m : u ∈ Q l) : phi x y u ∈ plus (y::l) := by
  by_cases small : l.length ≤ 3
  · rw [small_Q h.nd (List.length_pos_of_mem h.old) small] at m
    exact h.split_rel m
  by_cases g : l.length%2=1
  · exact h.even_split m (by omega) g
  exact h.odd_split m (by omega) (by omega)

theorem split_disjoint (p : Pair x y l) (m : u ∈ splitSpace x y l) (h : u ∈ Q l) :
    u ∈ plus l := by
  obtain ⟨v,hv,rfl⟩ := p.split_invisible m h
  have e := split_plus p.previous hv
  rwa [plus_perm (List.perm_cons_erase p.right).symm] at e

end
end Br4.LV

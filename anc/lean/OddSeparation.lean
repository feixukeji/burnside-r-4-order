import TwoSplits

/-! For odd arity (an even number of actors), B vanishes on the
common kernel and L detects its entire class modulo plus. -/
namespace Br4.LV
open Submodule Compare
noncomputable section
variable {I : Type} [DecidableEq I] {a b x y : I} {l : List I} {v : V I}
set_option maxHeartbeats 1050000

lemma Insertion.invisible_from_odd (h : Insertion x y l) (big : 3 ≤ l.length)
    (even : (l.length+1)%2=0) (small : Q l ≤ rel l) : Q (y::l) ≤ rel (y::l) := by
  intro u m
  obtain ⟨t,mt,q⟩ := h.cover m
  have x := h.join_rel (small mt)
  have g := (aff_eq (sup_le_sup_right (plus_rel _) _) q).mpr x
  obtain ⟨r,hr,b,hb,rfl⟩ := mem_sup.mp g
  have z := (Submodule.add_mem_iff_right _ (rel_Q h.pair.nd hr)).mp m
  exact add_mem hr (odd_injective h.pair even (by simp;omega) hb z)

theorem four_Q (nd : l.Nodup) (len : l.length=4) : Q l = rel l := by
  obtain ⟨x,y,p⟩ := choose_pair nd (by omega)
  have k := p.prev_length
  have h := p.previous.invisible_from_odd (by omega) (by omega)
    (small_Q p.previous.nd (by omega) (by omega)).le
  rw [Q_perm (List.perm_cons_erase p.right).symm,
    rel_perm (List.perm_cons_erase p.right).symm] at h
  exact le_antisymm h (rel_Q nd)

lemma Quad.zero_scalar (h : Quad a b x y l) (even : l.length%2=0)
    (big : 2 ≤ l.length) (m : v ∈ Q (a::b::x::y::l)) :
    Compare.B (a::b::x::y::l) v = 0 ∧
    (Compare.L (a::b::x::y::l) v=0 → v ∈ plus (a::b::x::y::l)) := by
  have k := both_pairs _ (by simp;omega : (a::b::x::y::l).length%2=0)
    _ _ _ _ h.left h.right h.remote m
  obtain ⟨u,hu,t,ht,e,lu,ut,bv⟩ := h.decompose even m k
  refine ⟨bv,fun z => h.split_sum even big m ?_⟩
  have g := h.left.delta_zero (by simp) hu (lu.symm.trans z)
  have r := h.right.delta_zero (by simp) ht (ut.symm.trans (lu.symm.trans z))
  have g' := mem_sup_left (T:=splitSpace x y (a::b::x::y::l)) g
  have r' := (sup_le_sup_right (le_sup_left (a:=plus (a::b::x::y::l))
    (b:=splitSpace a b (a::b::x::y::l))) (splitSpace x y _)) r
  exact (aff_eq (le_trans le_sup_left le_sup_left) e).mpr (add_mem g' r')

theorem odd_scalar (nd : l.Nodup) (len : 4 ≤ l.length) (even : l.length%2=0)
    (m : v ∈ Q l) : Compare.B l v=0 ∧ (Compare.L l v=0 → v ∈ plus l) := by
  by_cases base : l.length=4
  · rw [four_Q nd base] at m
    have b := same_order nd (by omega)
    rw [base,show bVal 4=0 by decide,show lVal 4=1 by decide] at b
    rcases rel_cases m with k|k
    · exact ⟨(plus_zero nd (by omega) k).1,fun _ => k⟩
    have g := plus_zero nd (by omega) k
    rw [map_add,map_add,b.1,b.2,add_zero] at g
    exact ⟨g.1,fun z => by rw [z,zero_add] at g;exact (one_ne_zero g.2).elim⟩
  match l with
  | [] | [_] | [_,_] | [_,_,_] => simp at len
  | a::b::x::y::r =>
    simp only [List.length_cons] at even base
    exact Quad.zero_scalar ⟨nd⟩ (by omega) (by omega) m

theorem Q_one_mod_four (nd : l.Nodup) (len : 4 ≤ l.length) (res : l.length%4=0) :
    Q l = rel l := by
  apply le_antisymm _ (rel_Q nd)
  intro v m
  have k := (same_order nd (by omega)).2
  rw [lVal,if_pos (by omega)] at k
  have sep := fun u h => (odd_scalar nd len (by omega) (v:=u) h).2
  rcases cases₂ (Compare.L l v) with e|e
  · exact plus_rel _ (sep _ m e)
  have h := cubic_mem (List.Perm.refl l)
  have g := sep _ (add_mem m (rel_Q nd h)) (by rw [map_add,k,e,two])
  exact (aff_eq (plus_rel _) g).mpr h

theorem cube_zero_three (nd : l.Nodup) (len : 4 ≤ l.length) (res : l.length%4=2) :
    cubic l ∈ plus l := by
  have e := (same_order nd (by omega)).2
  rw [lVal,if_neg (by omega)] at e
  exact (odd_scalar nd len (by omega) (rel_Q nd (cubic_mem (.refl _)))).2 e

end
end Br4.LV

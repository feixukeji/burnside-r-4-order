import FiltrationRank

/-! In even arity there is an opposite-end representative whose
difference is invisible. When the actor count is 3 modulo 4 we can
also take this difference to be an ordinary relation. -/
namespace Br4.LV
open Submodule Compare
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {o l : List I} {u v : V I}
set_option maxHeartbeats 1150000

lemma TwoNew.take_diff (h : TwoNew x y o) (big : 1 ≤ o.length)
    (m : v ∈ floorS x y (x::y::o)) (n : v ∈ Q (x::y::o))
    (b : Compare.B (x::y::o) v=1) :
    ∃ u ∈ words (x::y::o), ends x y u=1 ∧ v+diff x y u ∈ plus (x::y::o) := by
  obtain ⟨a,ha,_,⟨u,k,rfl⟩,rfl⟩ := mem_sup.mp m
  have p : (o++[x,y]).Perm (x::y::o) := List.perm_append_comm
  have z := (plus_zero (p.nodup_iff.mpr h.clean) (by simp;omega) ((plus_perm p).ge ha)).1
  rw [(on_Q h.clean n p).1,map_add,z,zero_add,(low_read h k).1] at b
  exact ⟨u,k,b,by rw [_root_.add_assoc,two,add_zero];exact ha⟩

lemma TwoNew.transfer_zero (h : TwoNew x y o) (big : 3 ≤ o.length) (odd : o.length%2=1)
    (m : v ∈ Q (x::y::o)) (e : Compare.L (x::y::o) v=0) :
    v ∈ floorS x y (x::y::o) := by
  obtain ⟨u,k,g⟩ := h.cover m
  have t := h.transfer_L (by omega) m k g
  have a := odd_scalar h.insert.nd (by simp;omega) (by simp;omega) k
  rw [e,a.1,add_zero] at t
  exact (Submodule.add_mem_iff_left _ (h.lift_zero (a.2 t.symm))).mp g

lemma comparison_unit (nd : l.Nodup) (big : 4≤l.length) (odd : l.length%2=1) :
    ∃ v ∈ Q l, Compare.B l v=1 ∧ Compare.L l v=0 := by
  have e := (same_order nd (by omega)).1
  rw [bVal,if_pos odd] at e
  have m := rel_Q nd (cubic_mem (.refl _))
  rcases cases₂ (Compare.L l (cubic l)) with k|k
  · exact ⟨_,m,e,k⟩
  obtain ⟨t,h⟩ := exists_special nd big
  refine ⟨_,add_mem m h.1,?_,?_⟩
  · rw [map_add,e,h.2.1,add_zero]
  · rw [map_add,k,h.2.2,two]

theorem Pair.even_end (p : Pair x y l) (big : 5 ≤ l.length) (odd : l.length%2=1) :
    ∃ u ∈ words l, ends x y u=1 ∧ diff x y u ∈ Q l := by
  obtain ⟨o,g,_⟩ := p.expose
  have h : TwoNew x y o := ⟨g.nodup_iff.mpr p.nd⟩
  have len := g.length_eq
  rw [List.length_cons,List.length_cons] at len
  obtain ⟨v,m,b,k⟩ := comparison_unit h.clean (by simp;omega) (by simp;omega)
  obtain ⟨u,t,a,z⟩ := h.take_diff (by omega) (h.transfer_zero (by omega) (by omega) m k) m b
  rw [←words_perm g,←Q_perm g]
  exact ⟨u,t,a,(aff_eq (plus_Q h.clean) z).mp m⟩

theorem TwoNew.corner (h : TwoNew x y o) (big : 3≤o.length) (res : (o.length+2)%4=3) :
    ∃ u ∈ words (x::y::o), ends x y u=1 ∧ diff x y u ∈ rel (x::y::o) := by
  have n := h.clean
  have g := rel_Q n (cubic_mem (.refl _))
  have k := same_order n (by simp;omega)
  rw [bVal,lVal,if_pos (by simp;omega),if_neg (by simp;omega)] at k
  have a := h.transfer_zero big (by omega) g k.2
  obtain ⟨u,m,p,q⟩ := h.take_diff (by omega) a g k.1
  exact ⟨u,m,p,(aff_eq (plus_rel _) q).mp (cubic_mem (.refl _))⟩

end
end Br4.LV

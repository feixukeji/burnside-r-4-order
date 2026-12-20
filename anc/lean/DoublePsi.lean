import WedgeSwap

/-! The end detector for an odd arity on a second transposition.
The second pair is consecutive in the indexing order. -/
namespace Br4.LV
open Plane Port Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y a b : I} {l s w : List I} {v : V I}
set_option maxHeartbeats 1000000

structure Quad (a b x y : I) (l : List I) : Prop where
  nd : (a::b::x::y::l).Nodup

omit [DecidableEq I] in
lemma order4 (a b x y : I) (l : List I) :
    (x::y::a::b::l).Perm (a::b::x::y::l) :=
  (List.perm_append_comm (l₁:=[x,y]) (l₂:=[a,b])).append_right l

omit [DecidableEq I] in
lemma Quad.swap (h : Quad a b x y l) : Quad x y a b l := ⟨(order4 _ _ _ _ _).nodup_iff.mpr h.nd⟩
omit [DecidableEq I] in
lemma Quad.first (h : Quad a b x y l) : TwoNew a b (x::y::l) := ⟨h.nd⟩
omit [DecidableEq I] in
lemma Quad.second (h : Quad a b x y l) : TwoNew x y (a::b::l) := h.swap.first
omit [DecidableEq I] in
lemma Quad.left (h : Quad a b x y l) : Pair a b (a::b::x::y::l) := h.first.pair
omit [DecidableEq I] in
lemma Quad.right (h : Quad a b x y l) : Pair x y (a::b::x::y::l) :=
  h.second.pair.order (order4 _ _ _ _ _).symm
omit [DecidableEq I] in
lemma Quad.low (h : Quad a b x y l) : TwoNew x y l := ⟨h.first.nd⟩
omit [DecidableEq I] in
lemma Quad.remote (h : Quad a b x y l) : Remote a b x y :=
  let r := h.first.apart x (by simp)
  let s := h.first.apart y (by simp)
  ⟨r.1.symm,s.1.symm,r.2.symm,s.2.symm⟩

lemma Quad.swap_ports (h : Quad a b x y l) :
    (ports (x::y::l)).map (Equiv.swap (actor x) (actor y)) = ports (y::x::l) := by
  have e : (l.map actor).map (Equiv.swap (actor x) (actor y))=l.map actor := by
    rw [List.map_map]
    apply List.map_congr_left
    intro z hz
    have g := h.low.apart _ hz
    simp [Equiv.swap_apply_of_ne_of_ne (show actor z≠actor x by simp [g.1])
      (show actor z≠actor y by simp [g.2])]
  simp only [ports,List.map_cons,e,Equiv.swap_apply_left,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (show basePoint ≠ actor x by simp) (show basePoint ≠ actor y by simp),
    Equiv.swap_apply_of_ne_of_ne (show tip ≠ actor x by simp) (show tip ≠ actor y by simp)]

lemma Quad.psi_word (h : Quad a b x y l) (w : List I) :
    (h.first.fresh.psi (col _ (diff x y (wt w)))).toAdd = Compare.M a b x y (wt w) := by
  rw [diff_wt,col_add,col_wt,col_wt,map_mul,toAdd_mul,psi_as_wedge h.first,psi_as_wedge h.first]
  have k : crossRead a b (w.map (Equiv.swap x y)) =
      (fun i j => crossRead a b w (Equiv.swap (actor x) (actor y) i) (Equiv.swap (actor x) (actor y) j)) :=
    funext fun i => funext fun j => cross_map h.remote _ _ _
  rw [k,←wedge_map_both _ (Equiv.swap (actor x) (actor y)) (crossRead a b w),h.swap_ports,←sym_cross h.right.ne]
  exact wedge_change _ [basePoint,tip] (l.map actor) _ _

theorem Quad.psi_diff (h : Quad a b x y l) (v : V I) :
    (h.first.fresh.psi (col _ (diff x y v))).toAdd = Compare.M a b x y v := by
  induction v using all_ind with
  | z => simp
  | m w => exact h.psi_word _
  | a _ _ u k => rw [map_add,col_add,map_mul,toAdd_mul,u,k,map_add]

lemma Quad.recover_end (h : Quad a b x y l) (even : l.length%2=0)
    (m : v ∈ words (a::b::x::y::l)) :
    (h.first.fresh.psi (col _ (diff a b v))).toAdd=ends a b v := by
  rw [h.first.diff_col m,h.first.fresh.factor (by simp;omega) (col_mem m),h.first.end_col m,
    toAdd_ofAdd]

lemma Quad.end_to_match (h : Quad a b x y l) (even : l.length%2=0)
    (m : v ∈ words (a::b::x::y::l)) {u : V I}
    (g : diff a b v + diff x y u ∈ Q (a::b::x::y::l)) :
    ends a b v=Compare.M a b x y u := by
  have e := congrArg (fun z => (h.first.fresh.psi z).toAdd) (mem_col.mp g).2
  dsimp only at e
  rwa [col_add,map_mul,toAdd_mul,map_one,toAdd_one,h.recover_end even m,h.psi_diff,LV.add_zero_iff] at e

end
end Br4.LV

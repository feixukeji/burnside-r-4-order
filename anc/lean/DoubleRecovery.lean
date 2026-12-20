import DoubleFiber

namespace Br4.Plane
open Finset Subgroup
noncomputable section
variable {I J : Type} [DecidableEq I] [DecidableEq J] {x y : I} {l w : List I}
  {f : I → J} {a b : List J}
set_option maxHeartbeats 900000

lemma Double.read (h : Double x y l f) (a b : List J) :
    h.toFresh.retrieve (bundle (x::y::l) f (a++f x::f x::b)) = bundle (x::l) f (a++f x::b) := by
  rw [h.expand,map_prod,bundle]
  apply prod_congr rfl
  intro w hw
  obtain ⟨s,t,rfl,q,rfl,rfl⟩ := h.short hw
  rw [Fintype.prod_bool,List.length_map,double_here,double_here,if_pos rfl,if_neg (by decide : false ≠ true),←h.toFresh.D_pair q]
  exact h.toFresh.retrieve_col q

theorem Double.lower (h : Double x y l f) :
    Nat.card (bundles (x::l) f) ≤ Nat.card (bundles (x::y::l) f) := by
  apply compare (f:=h.toFresh.retrieve)
  apply bundles_le
  intro v hv
  rw [List.map_cons] at hv
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (hv.mem_iff.mpr List.mem_cons_self)
  have q := (List.perm_middle.symm.trans hv).cons_inv
  have s : (a++f x::f x::b).Perm ((x::y::l).map f) := by
    rw [List.map_cons,List.map_cons,h.same]
    exact insert_pair _ _ q
  exact ⟨_,in_bundle s,h.read a b⟩

end
end Br4.Plane

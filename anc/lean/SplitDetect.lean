import GapKernel

/-! Every coordinate before a split can be recovered on the split
image. The corresponding statement for a fresh initial actor is
also useful when changing the starting label. -/
namespace Br4.LV
open Plane
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l w : List I} {u : V I}
set_option maxHeartbeats 1000000

omit [DecidableEq I] in
lemma TwoNew.insert (h : TwoNew x y l) : Insertion x y (x::l) :=
  ⟨List.nodup_cons.mpr ⟨h.fresh.left,h.nd⟩,List.mem_cons_self,(by
    intro m
    exact (List.mem_cons.mp m).elim h.fresh.diff.symm h.fresh.right)⟩

lemma TwoNew.recover (h : TwoNew x y l) (m : u ∈ words (x::l)) :
    h.fresh.retrieve (col (x::y::l) (phi x y u)) = col (x::l) u := by
  refine induction (p:=fun z => h.fresh.retrieve (col _ (phi x y z)) = col _ z) m (by simp) ?_ ?_
  · intro w q
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr List.mem_cons_self)
    have k := (List.perm_middle.symm.trans q).cons_inv
    rw [phi_wt,h.insert.expand_at q,h.diff_col (atom (insert_pair x y k)),col_wt,col_wt]
    exact h.fresh.retrieve_col k
  · intro v z _ _ a b;rw [map_add,col_add,map_mul,a,b,col_add]

theorem Insertion.detect (h : Insertion x y l) (m : u ∈ words l) (e : phi x y u ∈ Q (y::l)) :
    u ∈ Q l := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp h.old
  have p : (x::(a++b)).Perm (a++x::b) := List.perm_middle.symm
  have q := (List.Perm.swap _ _ _).trans (p.cons y)
  have z : TwoNew x y (a++b) := ⟨q.nodup_iff.mpr h.pair.nd⟩
  rw [←Q_perm q,mem_col] at e
  rw [←words_perm p] at m
  rw [←Q_perm p,mem_col,←z.recover m,e.2,map_one]
  exact ⟨m,rfl⟩

lemma Insertion.j_words (h : Insertion x y l) (m : u ∈ words l) : j x y u ∈ words (y::l) :=
  h.pair.J_sub (Submodule.mem_sup_right (h.j_adj m))
lemma Insertion.phi_words (h : Insertion x y l) (m : u ∈ words l) : phi x y u ∈ words (y::l) :=
  h.pair.diff_mem (h.j_words m)

theorem Insertion.adj_kernel (h : Insertion x y l) (m : u ∈ words l)
    (g : j x y u ∈ plus (y::l) ⊔ S x y (y::l)) : u ∈ Q l := by
  apply h.detect m
  obtain ⟨a,ha,_,⟨b,_,rfl⟩,e⟩ := Submodule.mem_sup.mp g
  rw [phi,LinearMap.comp_apply,←e,map_add,diff_sq,add_zero]
  exact plus_Q h.pair.nd (h.pair.plus_diff ha)

end
end Br4.LV

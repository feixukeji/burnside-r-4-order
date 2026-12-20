import TraceRetrieval

/-! The split on x,y remains injective on the contracted readings
for a disjoint pair a,b. -/
namespace Br4.LV
open Plane Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {a b x y : I} {l s t : List I} {v : V I}
set_option maxHeartbeats 1100000

omit [DecidableEq I] in
lemma Quad.new_order (_h : Quad a b x y l) :
    (y::a::b::x::l).Perm (a::b::x::y::l) :=
  (List.perm_middle (l₁:=[a,b,x])).symm

omit [DecidableEq I] in
lemma Quad.prev_order (_h : Quad a b x y l) :
    (x::a::b::l).Perm (a::b::x::l) := (List.perm_middle (l₁:=[a,b])).symm

lemma Quad.trace_pair (h : Quad a b x y l) (q : (s++x::t).Perm (a::b::x::l)) :
    h.low.fresh.retrieve (h.first.fresh.trace (col _ (phi x y (wt (s++x::t))))) =
      h.old_pair.fresh.trace (col _ (wt (s++x::t))) := by
  have g := (List.perm_middle.symm.trans (q.trans h.prev_order.symm)).cons_inv
  have r := (h.order_insert.target q).trans h.new_order
  rw [h.order_insert.expand_at q] at r
  have k := h.right.reorder r
  have sw (w) (m : w ⊆ s++t) : List.map (Equiv.swap x y) w=w :=
    Block.Apart.fixed (fun i hi => h.second.apart _ (g.mem_iff.mp (m hi)))
  rw [List.map_append,sw s (List.subset_append_left _ _),List.map_cons,List.map_cons,
    sw t (List.subset_append_right _ _),Equiv.swap_apply_left,Equiv.swap_apply_right] at k
  rw [h.order_insert.phi_at q,col_add,col_wt,col_wt,col_wt,map_mul]
  funext d
  let e := h.low.fresh.splitProbe d
  change (h.first.fresh.trace _ * h.first.fresh.trace _) e = _
  rw [Pi.mul_apply,h.first.fresh.trace_col r,h.first.fresh.trace_col k,
    h.old_pair.fresh.trace_col q,←ofAdd_add]
  apply congrArg Multiplicative.ofAdd
  have p (s : Env) (f j : Paint → Plane.F) :
      Plane.total s (fun c => f c + j c) = Plane.total s f + Plane.total s j := total_add ..
  unfold traceAt
  simp only [p]
  rw [add_add_add_comm,add_add_add_comm (Plane.total _ (withPair _ _ _ _ .p .t))]
  rw [h.reduce_at g d .axis .axis,h.reduce_at g d .p .t,h.reduce_at g d .t .p]

theorem Quad.retrieve (h : Quad a b x y l) (m : v ∈ words (a::b::x::l)) :
    h.low.fresh.retrieve (h.first.fresh.trace (col _ (phi x y v))) =
      h.old_pair.fresh.trace (col _ v) := by
  refine induction (p:=fun u => h.low.fresh.retrieve (h.first.fresh.trace (col _ (phi x y u))) =
    h.old_pair.fresh.trace (col _ u)) m (by simp) ?_ ?_
  · intro w q
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr (by simp : x∈a::b::x::l))
    exact h.trace_pair q
  · intro u v _ _ r t;rw [map_add,col_add,col_add,map_mul,map_mul,map_mul,r,t]

theorem Quad.pull_J (h : Quad a b x y l) (even : l.length%2=0) (pos : 2≤l.length)
    (m : v ∈ words (a::b::x::l)) (k : phi x y v ∈ floorJ a b (a::b::x::y::l)) :
    v ∈ floorJ a b (a::b::x::l) := by
  refine h.old_pair.contraction_kernel (by simp;omega) (by simp;omega) m ?_
  rw [←h.retrieve m,h.first.trace_floor k,map_one]

end
end Br4.LV

import PairDetect

/-! Contraction with the inverse form kills both parts of J. -/
namespace Br4.LV
open Plane Tone Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y z : I} {l s t w : List I} {u v : V I}
set_option maxHeartbeats 1000000

lemma adjacent_cap (r o : Tone) (s t : Plane.W) :
    comb r o (s++axis::axis::t) + (comb r o (s++p::Tone.t::t) +
      comb r o (s++Tone.t::p::t)) = 0 := by
  have e (w : Plane.W) : comb r o (s++w) = comb (s.foldl bracket r) o w := by
    rw [comb,comb,List.foldl_append]
  rw [e,e,e,comb_pair,comb_v]
  exact two _

lemma TwoNew.adj_value (h : TwoNew x y l) (q : (s++t).Perm l) (P : Probe I) (c : Paint) :
    traceAt x y P (s++x::y::t) c = 0 := by
  have g {a : List I} (m : a ⊆ s++t) (u v : Tone) :
      a.map (insertColors x y (c ∘ P.label) u v) = a.map (c ∘ P.label) := by
    apply List.map_congr_left
    intro i hi
    have d := h.apart i (q.mem_iff.mp (m hi))
    simp [insertColors,d.1,d.2]
  have left (u v : Tone) : insertColors x y (c ∘ P.label) u v x = u := by simp [insertColors]
  have right (u v : Tone) : insertColors x y (c ∘ P.label) u v y = v := by
    simp [insertColors,h.pair.ne.symm]
  simp only [traceAt,withPair,List.map_append,List.map_cons,g (List.subset_append_left s t),
    g (List.subset_append_right s t),left,right]
  exact adjacent_cap _ _ _ _

omit [DecidableEq I] in
lemma pair_remove (q : (s++x::y::t).Perm (x::y::l)) : (s++t).Perm l :=
  (((List.perm_middle.cons _).symm.trans List.perm_middle.symm).trans q).cons_inv.cons_inv

lemma TwoNew.trace_adj (h : TwoNew x y l) (q : (s++x::y::t).Perm (x::y::l)) :
    h.fresh.trace (column _ (s++x::y::t)) = 1 := by
  funext d
  rw [h.fresh.trace_col q]
  have g : Plane.total d.val.vars (traceAt x y d.val (s++x::y::t)) = 0 :=
    Finset.sum_eq_zero fun _ _ => h.adj_value (pair_remove q) _ _
  rw [g,ofAdd_zero];rfl

lemma TwoNew.trace_J (h : TwoNew x y l) (m : u ∈ J x y (x::y::l)) :
    h.fresh.trace (col _ u) = 1 := by
  obtain ⟨_,⟨w,k,rfl⟩,b,hb,rfl⟩ := mem_sup.mp m
  have a : h.fresh.trace (col _ b) = 1 := by
    refine span_ind (p:=fun v => h.fresh.trace (col _ v)=1) hb (by simp) ?_ ?_
    · rintro _ ⟨s,t,q,rfl⟩;rw [col_wt];exact h.trace_adj q
    · intro _ _ _ _ hu hv;rw [col_add,map_mul,hu,hv,one_mul]
  rw [col_add,map_mul,a,mul_one,h.diff_col k]
  exact MonoidHom.mem_ker.mp (h.fresh.trace_D (col_mem k))

lemma TwoNew.trace_floor (h : TwoNew x y l) (m : u ∈ floorJ x y (x::y::l)) :
    h.fresh.trace (col _ u)=1 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp m
  rw [col_add,map_mul,h.trace_J hb,(mem_col.mp (rel_Q h.clean ha)).2,map_one,mul_one]

lemma TwoNew.congr_trace (h : TwoNew x y l) (m : u+v ∈ floorJ x y (x::y::l)) :
    h.fresh.trace (col _ u)=h.fresh.trace (col _ v) := by
  have k := h.trace_floor m
  rw [col_add,map_mul] at k
  exact mul_right_cancel (k.trans (vector_two _).symm)

theorem TwoNew.trace_front (h : TwoNew x y l) (ne : l≠[]) (m : u ∈ words l) :
    h.fresh.trace (col _ (front x y u)) = col l u := by
  refine induction (p:=fun v => h.fresh.trace (col _ (front x y v)) = col l v) m
    (by simp) ?_ ?_
  · intro w q
    induction w using List.reverseRecOn with
    | nil => exact (ne (List.perm_nil.mp q.symm)).elim
    | append_singleton a z _ =>
      have mz := q.mem_iff.mp (show z ∈ a++[z] by simp)
      have k := h.congr_trace (h.move_mod mz (atom q))
      have off := (lone (s:=a) (t:=[]) (z:=z) (q.nodup_iff.mpr h.nd)).1
      rw [sep_wt,sep_at _ _ off (by simp),col_wt] at k
      have v := h.fresh.trace_U q
      obtain ⟨_,p,r⟩ := U_orders q x y
      have b := h.trace_adj (s:=a++[z]) (t:=[]) (by simpa using r)
      rw [List.append_assoc,List.singleton_append] at b
      rw [U,map_mul,map_mul,h.trace_adj (s:=a) (t:=[z]) p,b,mul_one,mul_one] at v
      rw [col_wt];exact k.symm.trans v
  · intro _ _ _ _ a b;rw [map_add,col_add,map_mul,a,b,col_add]

end
end Br4.LV

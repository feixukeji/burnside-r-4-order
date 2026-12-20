import TripleSymmetry

/-! When an adjacent pair is merged the sum of three end tests becomes the end test of the merged and remaining positions. -/
namespace Br4.LV
open Submodule Triples
noncomputable section
variable {I : Type} [DecidableEq I] {l w s t : List I} {x y z : I} {v : V I}
set_option maxHeartbeats 1100000

variable {r : List I}

lemma three_ends (h : Triangle x y z l) (v : V I) :
    triEnd x y z v=ends x y v + ends x z (diff x y v) := by
  rw [diff_eq,map_add,end_tau,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne h.side.symm
    h.last.ne.symm,triEnd_eq,_root_.add_assoc]

lemma triEnd_last (h : Triangle x y z l) (v : V I) :
    triEnd x y z (diff y z v) = 0 := by
  rw [diff_eq,map_add,LV.add_zero_iff,triEnd_eq,triEnd_eq,end_tau,end_tau,end_tau,
    Equiv.swap_apply_of_ne_of_ne h.first.ne h.side,Equiv.swap_apply_left,
    Equiv.swap_apply_right,end_swap z y,add_comm (ends x z v)]

lemma end_exact (nd : (s++x::(t++z::r)).Nodup) :
    ends x z (wt (s++x::(t++z::r)))=if s=[] ∧ r=[] then 1 else 0 := by
  rw [ends_wt,EndTest.exact_test nd]
  split <;> rfl

lemma Third.end_join (h : Third x y z l) (m : v ∈ words l) :
    ends x y (j x y v) = 0 := by
  obtain ⟨r,q,_⟩ := h.ins.pair.expose
  have g : TwoNew x y r := ⟨q.nodup_iff.mpr h.ins.pair.nd⟩
  have b : r ≠ [] := by
    have k := q.mem_iff.mpr (List.mem_cons_of_mem y h.both.right)
    rintro rfl;simp [h.both.ne.symm,h.zne] at k
  exact Compare.end_adj g b ((adj_perm _ _ q).ge (h.ins.j_adj m))

lemma Third.end_before (h : Third x y z l) (q : (s++x::(t++z::r)).Perm l) :
    ends x z (phi x y (wt (s++x::(t++z::r))))=ends x z (wt (s++x::(t++z::r))) := by
  have d := (h.ins.target q).nodup_iff.mpr h.ins.pair.nd
  rw [h.ins.expand_at q] at d
  have e := ((List.Perm.swap x y _).append_left s).nodup_iff.mpr d
  rw [h.ins.phi_at q,map_add,end_exact (q.nodup_iff.mpr h.ins.nd)]
  have a := end_exact (s:=s) (x:=x) (t:=y::t) (z:=z) (r:=r) d
  have b := end_exact (s:=s++[y]) (x:=x) (t:=t) (z:=z) (r:=r) (by simpa using e)
  simpa using congrArg₂ (·+·) a b

lemma Third.end_after (h : Third x y z l) (q : (s++z::(t++x::r)).Perm l) :
    ends x z (phi x y (wt (s++z::(t++x::r))))=ends x z (wt (s++z::(t++x::r))) := by
  have p : (s++z::t++x::r).Perm l := by simpa using q
  have d := (h.ins.target p).nodup_iff.mpr h.ins.pair.nd
  rw [h.ins.expand_at p] at d
  have e := ((List.Perm.swap x y _).append_left (s++z::t)).nodup_iff.mpr d
  have a := end_exact (s:=s) (x:=z) (t:=t) (z:=x) (r:=y::r) (by simpa using d)
  have b := end_exact (s:=s) (x:=z) (t:=t++[y]) (z:=x) (r:=r) (by simpa using e)
  rw [end_swap x z,end_exact (q.nodup_iff.mpr h.ins.nd),
    show s++z::(t++x::r)=s++z::t++x::r by simp,h.ins.phi_at p,map_add]
  simpa using congrArg₂ (·+·) a b

theorem Third.end_merge (h : Third x y z l) (m : v ∈ words l) :
    triEnd x y z (j x y v)=ends x z v := by
  rw [three_ends h.tri,h.end_join m,zero_add]
  refine eq_on (f:=(ends x z).comp (phi x y)) m ?_
  intro w q
  obtain ⟨s,t,r,k,p|p⟩ := h.both.both_orders q
  · subst w;exact h.end_before k
  rw [tau_layout h.both k] at p
  subst w;exact h.end_after q

end
end Br4.LV

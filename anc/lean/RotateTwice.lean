import RotateRoot

/-! Exchanging the two branches on either side of a root, and its
consequences for reversal. These identities hold on formal lists. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {z : I} {s t l w : List I} {a b u v : V I}
set_option maxHeartbeats 800000

lemma rot_exchange (ha : a ∈ avoid z) (hb : b ∈ avoid z) (hw : z ∉ w) :
    rot z (a⊙dyn z (wt w)⊙b) = wt w ⊙ dyn z a ⊙ b := by
  induction w using List.reverseRecOn generalizing a b with
  | nil =>
    rw [dyn,ad_wt,act_nil,nil_mul,rot_mul ha hb]
  | append_singleton w i ih =>
    simp only [List.mem_append,List.mem_singleton,not_or] at hw
    have ni := avoid_letter hw.2
    have k := ih ha (avoid_mul ni hb) hw.1
    have t := ih (avoid_mul ha ni) hb hw.1
    have e : dyn z (wt (w++[i])) = lie (dyn z (wt w)) (wt [i]) := by
      rw [dyn,ad_wt,act_last,ad_wt]
    have v : dyn z (a⊙wt [i]) = lie (dyn z a) (wt [i]) := by
      rw [dyn,ad_mul,ad_wt,act_one]
    rw [e,lie,mul_add,add_mul,map_add,←LV.mul_assoc a (dyn z _),
        LV.mul_assoc (a⊙dyn z _),k,←LV.mul_assoc a (wt [i]),t,v,lie,mul_add,add_mul,
        ←wt_wt]
    simp only [LV.mul_assoc]
    rw [←_root_.add_assoc,two,zero_add]

lemma rot_interchange (ha : a ∈ avoid z) (hb : b ∈ avoid z) (m : u ∈ avoid z) :
    rot z (a⊙dyn z u⊙b) = u ⊙ dyn z a ⊙ b := by
  refine part_ind (d:=fun u => rot z (a⊙dyn z u⊙b) = u⊙dyn z a⊙b) m
    (by simp) (fun _ h => rot_exchange ha hb h) ?_
  intro u v h k
  rw [map_add (dyn z),mul_add,add_mul,map_add,h,k,add_mul,add_mul]

lemma rot_dyn (hb : b ∈ avoid z) (m : u ∈ avoid z) :
    rot z (dyn z u⊙b) = u ⊙ wt [z] ⊙ b := by
  have e := rot_interchange (avoid_last (List.not_mem_nil (a:=z))) hb m
  rwa [nil_mul,dyn,ad_wt,act_nil] at e

lemma rot_sq (n : l.Nodup) (k : z ∈ l) (m : u ∈ words l) : rot z (rot z u)=u := by
  refine eq_on (f:=(rot z).comp (rot z)) (g:=LinearMap.id) m ?_
  intro w q
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr k)
  obtain ⟨a,b⟩ := lone (q.nodup_iff.mpr n)
  rw [LinearMap.comp_apply,rot_at a b,rot_dyn (avoid_last b) (avoid_last a),
    wt_wt,wt_wt,List.append_assoc,List.singleton_append];rfl

lemma rot_rev (n : l.Nodup) (k : z ∈ l) (m : u ∈ words l) :
    rot z (rev (rot z u)) = rev (rot z (rev u)) := by
  refine eq_on (f:=(rot z).comp (rev.comp (rot z))) (g:=rev.comp ((rot z).comp rev)) m ?_
  intro w q
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr k)
  obtain ⟨a,b⟩ := lone (q.nodup_iff.mpr n)
  have revt : z ∉ t.reverse := by simpa
  have revs : z ∉ s.reverse := by simpa
  simp only [LinearMap.comp_apply,rot_at a b,rev_mul,rev_wt,(prim_dyn z s).reverse]
  rw [←mul_nil (wt t.reverse ⊙ _),rot_exchange (avoid_last revt) (avoid_last (by simp)) a,mul_nil,
    List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append,
    rot_at revt revs,rev_mul,rev_wt,List.reverse_reverse,(prim_dyn _ _).reverse]

end
end Br4.LV

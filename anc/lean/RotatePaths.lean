import RotateRelations
import WordColors

/-! The change of initial letter transports all paired readings.
At the level of specified colors this is Jacobi at the moved slot. -/
namespace Br4.LV
open Plane
noncomputable section
variable {I : Type} {z : I} {l s t : List I} {u : V I}
set_option maxHeartbeats 900000

lemma read_dyn (z : I) (s t : List I) (r o : Tone) (g : I → Tone) :
    see r o g (dyn z (wt s)⊙wt t) =
    comb r o ((s.map g).foldl Plane.bracket (g z)::t.map g) := by
  induction s using List.reverseRecOn generalizing r t with
  | nil => rw [dyn,ad_wt,act_nil,wt_wt,see_wt];rfl
  | append_singleton s i ih =>
    have e : dyn z (wt (s++[i]))=lie (dyn z (wt s)) (wt [i]) := by
      rw [dyn,ad_wt,act_last,ad_wt]
    rw [e,lie,add_mul,map_add,LV.mul_assoc,LV.mul_assoc (wt [i]),
      wt_wt,wt_mul [i],see_head,ih,ih,List.map_append,List.map_singleton,List.map_append,List.map_singleton,List.foldl_append,
      List.foldl_cons,List.foldl_nil,List.singleton_append]
    exact comb_pair _ _ _ _ _

variable [DecidableEq I]
def swapInput (z : I) (P : Probe I) : Probe I :=
  { P with input := P.label z, label := fun i => if i=z then P.input else P.label i }

lemma swapInput_map (z : I) (P : Probe I) (h : z ∉ l) :
    l.map (swapInput z P).label=l.map P.label := by
  apply List.map_congr_left
  intro i hi
  simp [swapInput,show i≠z from fun e => h (e ▸ hi)]

lemma swapInput_good {P : Probe I} (nd : l.Nodup) (m : z ∈ l) (h : P.valid l) :
    (swapInput z P).valid l := by
  have q := (List.perm_cons_erase m).symm
  have r := (List.nodup_cons.mp (q.nodup_iff.mpr nd)).1
  have g := valid_perm h q
  apply valid_perm (p:=q.symm)
  have a : (swapInput z P).label z=P.input := by simp [swapInput]
  rw [Probe.valid,List.map_cons,swapInput_map z P r,a]
  rw [Probe.valid,List.map_cons] at g
  exact g.perm (by
    change (P.label z::P.output::P.input::_).Perm _
    exact (List.Perm.swap _ _ _).trans
      (((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)))

lemma see_rot (z : I) (P : Probe I) (c : Paint) (hs : z ∉ s) (ht : z ∉ t) :
    paint P (rot z (wt (s++z::t))) c = paint (swapInput z P) (wt (s++z::t)) c := by
  have e : (swapInput z P).label z=P.input := by simp [swapInput]
  have same {w : List I} (m : z ∉ w) : w.map (c ∘ (swapInput z P).label)=w.map (c ∘ P.label) := by
    rw [←List.map_map,swapInput_map _ _ m,List.map_map]
  rw [paint,paint,rot_at hs ht,read_dyn,see_wt,List.map_append,List.map_cons,
    same hs,same ht,Function.comp_apply,Function.comp_apply,e]
  rw [comb,comb,List.foldl_append,List.foldl_cons,List.foldl_cons,Plane.comm (c P.input)]
  rfl

theorem rot_Q (nd : l.Nodup) (m : z ∈ l) (k : u ∈ Q l) : rot z u ∈ Q l := by
  refine mem_Q.mpr ⟨rot_words (Q_sub _ k) _,?_⟩
  intro P hp
  refine Eq.trans ?_ ((mem_Q.mp k).2 _ (swapInput_good nd m hp))
  refine eq_on (f:=(listen P).comp (rot z)) (Q_sub _ k) ?_
  intro w q
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr m)
  obtain ⟨a,b⟩ := lone (q.nodup_iff.mpr nd)
  rw [LinearMap.comp_apply,listen_total,listen_total]
  exact Finset.sum_congr rfl (fun c _ => see_rot z P (color c) a b)

end
end Br4.LV

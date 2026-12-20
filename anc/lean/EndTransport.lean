import TripleEnds

/-! The end reading and the pair difference under a root change or an injective relabeling of the used alphabet. -/
namespace Br4.LV
open Submodule Triples
noncomputable section
variable {I : Type} [DecidableEq I] {l w s t : List I} {x y z : I} {v : V I}
set_option maxHeartbeats 1100000

open Plane
open Plane.Tone (axis)
open Plane.Port (actor)

lemma Pair.read_end (h : Pair x y l) (m : v ∈ words l) :
    ends x y v=see axis axis (simple x y ∘ actor) v := by
  refine eq_on m ?_
  intro w p
  obtain ⟨o,q,_⟩ := h.expose
  have a : TwoNew x y o := ⟨q.nodup_iff.mpr h.nd⟩
  have b := a.score (p.trans q.symm)
  rw [a.fresh.ends_col] at b
  rw [ends_wt,←b,see_wt]
  rfl

lemma Pair.end_rotate (h : Pair x y l) (m : v ∈ words l) (k : z∈l) (u : z≠x) (g : z≠y) :
    ends x y (rot z v)=ends x y v := by
  rw [h.read_end (rot_words m _),h.read_end m]
  refine eq_on (f:=(see axis axis (simple x y ∘ actor)).comp (rot z)) m ?_
  intro w q
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr k)
  obtain ⟨a,b⟩ := lone (q.nodup_iff.mpr h.nd)
  have d : (simple x y ∘ actor) z=axis := by simp [simple,polar,Plane.put,u,g]
  rw [LinearMap.comp_apply,rot_at a b,read_dyn,see_wt,List.map_append,List.map_cons,d]
  rw [comb,comb,List.foldl_append,List.foldl_cons,List.foldl_cons,Plane.comm axis]

lemma Pair.rot_diff (h : Pair x y l) (m : v ∈ words l) (k : z∈l) (u : z≠x) (g : z≠y) :
    diff x y (rot z v)=rot z (diff x y v) := by
  rw [diff_eq,diff_eq,map_add,tau_rot _ _ m h.nd k,Equiv.swap_apply_of_ne_of_ne u g]

variable {J : Type} [DecidableEq J] {f : I → J}

lemma Pair.rename_rules (h : Pair x y l) (n : (l.map f).Nodup) (m : v ∈ words l) :
    ends (f x) (f y) (rename f v)=ends x y v ∧
    diff (f x) (f y) (rename f v)=rename f (diff x y v) := by
  have inj := (List.nodup_map_iff_inj_on h.nd).mp n
  have a (i : I) (hi : i∈l) : f i=f x ↔ i=x :=
    ⟨fun b => inj i hi x h.left b,by rintro rfl;rfl⟩
  have b (i : I) (hi : i∈l) : f i=f y ↔ i=y :=
    ⟨fun d => inj i hi y h.right d,by rintro rfl;rfl⟩
  constructor
  · refine eq_on (f:=(ends (f x) (f y)).comp (rename f)) m ?_
    intro w q
    rw [LinearMap.comp_apply,rename_wt,ends_wt,ends_wt,EndTest.test,EndTest.test,List.map_map]
    have eq : w.map (EndTest.mark (f x) (f y) ∘ f)=w.map (EndTest.mark x y) := by
      apply List.map_congr_left
      intro i k
      simp only [Function.comp_apply,EndTest.mark,a i (q.mem_iff.mp k),b i (q.mem_iff.mp k)]
    rw [eq]
  · refine eq_on (f:=(diff (f x) (f y)).comp (rename f)) (g:=(rename f).comp (diff x y)) m ?_
    intro w q
    rw [LinearMap.comp_apply,LinearMap.comp_apply,rename_wt,diff_wt,diff_wt,map_add,
      rename_wt,rename_wt,List.map_map,List.map_map]
    congr 2
    apply List.map_congr_left
    intro i k
    by_cases p : i=x
    · subst i;simp
    by_cases r : i=y
    · subst i;simp
    rw [Function.comp_apply,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne p r,
      Equiv.swap_apply_of_ne_of_ne (mt (a _ (q.mem_iff.mp k)).mp p) (mt (b _ (q.mem_iff.mp k)).mp r)]

end
end Br4.LV

import FamilyMerge
import TripleEnds

/-! The interchange relation for a square and the matching single input in the Engel quotient, in either parity. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

open Submodule Triples
variable [DecidableEq I]

lemma fan_same (p : f x=f y) (q : f y=f z) (v : V I) :
    read e G u f (fan x y z v)=read e G u f v := by
  rw [fan_eq,map_add,map_add,fold_swap e G q,fold_swap e G (p.trans q),LV.two,zero_add]

theorem triple_zero (h : Third x y z l) (p : f x=letter a) (q : f y=letter a) (c : f z=letter a)
    (big : 4≤l.length) (m : v ∈ words l) (b : ends x z v=0)
    (w : sym x y z (j x y v) ∈ Q (y::l)) : read e G u (assign f x (square a)) v=0 := by
  rw [←join_read e G u h.ins p q m,←fan_same e G (p.trans q.symm) (q.trans c.symm)]
  rw [sym,LinearMap.comp_apply] at w
  exact merge_zero e G h.ins p q big (fan_mem h.tri (h.ins.j_mem m))
    (by rw [end_fan h.tri,h.end_merge m,b]) w

lemma triple_diff (h : Third x y z l) (p : f x=letter a) (q : f y=letter a) (c : f z=letter a)
    (big : 4≤l.length) (m : v ∈ words l) : read e G u (assign f x (square a)) (diff x z v)=0 := by
  refine triple_zero e G h p q c big (h.both.diff_mem m) ?_ (h.sym_Q m)
  rw [diff_eq,map_add,end_tau,Equiv.swap_apply_left,Equiv.swap_apply_right,end_swap z x,LV.two]

theorem triple_swap (h : Pair x z l) (p : f x=square a) (c : f z=letter a)
    (big : 4≤l.length) : S x z l ≤ LinearMap.ker (read e G u f) := by
  let r : Option I → Slot A := fun i => Option.elim i (letter a) (assign f x (letter a))
  have k : Third (some x) none (some z) (l.map some) :=
    ⟨⟨h.nd.map (Option.some_injective _),List.mem_map_of_mem h.left,by simp⟩,
      ⟨h.nd.map (Option.some_injective _),List.mem_map_of_mem h.left,List.mem_map_of_mem h.right,
        by simp [h.ne]⟩⟩
  have px : r (some x)=letter a := assign_self ..
  have pz : r (some z)=letter a := by simp [r,assign,h.ne.symm,c]
  rintro _ ⟨v,m,rfl⟩
  have b := triple_diff e G (u:=u) k px rfl pz (by simpa) (rename_mem some m)
  rw [←rename_diff _ (Option.some_injective _),read_rename] at b
  rw [LinearMap.mem_ker]
  refine (read_eq e G (h.diff_mem m) ?_).trans b
  intro i _
  by_cases hi : i=x
  · subst i;simpa using p
  simp [r,assign,hi]

omit [DecidableEq I] in
theorem triple_adj (u : Slot A) (p : f x=square a) (c : f z=letter a) (l : List I) :
    adj x z l ⊔ adj z x l ≤ LinearMap.ker (read e G u f) := by
  refine sup_le (adj_le ?_) (adj_le ?_)
  · intro s t _
    rw [LinearMap.mem_ker,read_wt,List.map_append,List.map_cons,List.map_cons,p,c,appendValue,
      value,Forms.sq,cube_zero]
    rfl
  intro s t _
  rw [LinearMap.mem_ker,read_wt,List.map_append,List.map_cons,List.map_cons,p,c,appendValue]
  change (G.read e (join e _ (letter a)) (square a::_)).toAdd=0
  rw [Forms.sq]
  exact congrArg Multiplicative.toAdd (cube_zero e G (applyList e u (s.map f)) a (t.map f))

end
end Br4.Fold

import SeedCompare
import SeedScore

/-! Restricting three increments to squarefree support is the three-way
spread, also when fixed actors are interleaved between the columns. -/
namespace Br4.Cyclic.Scan
open Scalar
variable {I : Type} [DecidableEq I] {w : List I}
set_option maxHeartbeats 1600000

def cutTest (w : List I) (f : Test I) : Test I := fun a b c =>
  if (a++b++c).Perm w then f a b c else 0

lemma restricted (hw : w.Nodup) (f : Test I) :
    original w (cutTest w f) = spread w f := by
  have small (t : List I) (l : t.length<w.length) :
      useAll t (cutTest w f) = 0 := by
    refine (use_congr _ _ _ ?_).trans (use_zero _)
    intro a b c m
    have no : ¬ (a++b++c).Perm w := by
      intro k
      have sub : w ⊆ t := by
        intro j hj
        have z := k.mem_iff.mpr hj
        simpa only [List.mem_append,or_assoc] using (show j∈t from
          (m.1 j).mpr (by simpa only [List.mem_append,or_assoc] using z))
      exact l.not_ge (hw.subperm sub).length_le
    exact if_neg no
  have eq : original w (cutTest w f) = useAll w (cutTest w f) := by
    by_cases he : w=[]
    · rw [original_sum,he];simp [subwords,Marks.subs]
    obtain ⟨s,e,m⟩ := Block.proper w he
    have z : ((s.map (fun l => useAll l (cutTest w f))).sum) = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      exact small t (m t ht)
    rw [original_sum,subwords,e,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
      z,zero_add,List.map_singleton,List.sum_singleton,small []
        (List.length_pos_iff.mpr he),zero_add]
  rw [eq,←use_exact]
  apply use_congr
  intro a b c m
  have h : (a++b++c).Perm w ↔ a.length+b.length+c.length=w.length := by
    refine ⟨fun p => by simpa only [List.length_append] using p.length_eq,?_⟩
    intro l
    have sub : w ⊆ a++b++c := fun j hj => by
      simpa only [List.mem_append,or_assoc] using (m.1 j).mp hj
    exact ((hw.subperm sub).perm_of_length_le (by rw [List.length_append,List.length_append,l])).symm
  simp only [level,cutTest,h]

def positive (f : Test I) : Test I := fun a b c =>
  if a.isEmpty || b.isEmpty || c.isEmpty then 0 else f a b c

lemma columns (hw : w.Nodup) (f : Test I) :
    (((Marks.subs w).map fun a => ((Marks.subs w).map fun b =>
      ((Marks.subs w).map fun c => cutTest w f a b c).sum).sum).sum) =
        spread w (positive f) := by
  rw [←restricted hw]
  have pos (a : List I) (m : a∈Marks.subs w) : a.isEmpty=false :=
    List.isEmpty_eq_false_iff.mpr (Cubic.nonempty_sub m)
  have h : cutTest w (positive f) = positive (cutTest w f) := by
    funext a b c
    simp only [cutTest,positive]
    split_ifs <;> rfl
  rw [h]
  simp only [original,subwords,List.map_cons,List.sum_cons,positive,List.isEmpty_nil,
      Bool.true_or,Bool.or_true,ite_true,List.sum_map_zero,zero_add]
  apply congrArg List.sum;apply List.map_congr_left;intro a ha
  apply congrArg List.sum;apply List.map_congr_left;intro b hb
  apply congrArg List.sum;apply List.map_congr_left;intro c hc
  simp [pos _ ha,pos _ hb,pos _ hc]

omit [DecidableEq I] in
lemma spread_plus (w : List I) (f g : Test I) :
    spread w (fun a b c => f a b c+g a b c)=spread w f+spread w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons i w ih =>
    rw [spread,spread,spread,←ih]
    apply congrArg (spread w);funext a b c
    simp only [branch];ac_rfl

end Br4.Cyclic.Scan

namespace Br4.Cyclic.Scan
open LV Compare
noncomputable section
variable {I : Type} [DecidableEq I] {w : List I}
set_option maxHeartbeats 1500000

def tri (x b : I) (u v t : V I) :=
  wt [x]⊙u⊙wt [b]⊙v⊙t + u⊙wt [b]⊙wt [x]⊙v⊙t

omit [DecidableEq I] in
lemma tri_sum (x b : I) (L : List (List I)) :
    tri x b (total L) (total L) (total L) =
      (L.map fun u => (L.map fun v => (L.map fun t => tri x b (wt u) (wt v) (wt t)).sum).sum).sum := by
  have one (l : List (List I)) (v t : V I) :
      tri x b (total l) v t=(l.map fun u => tri x b (wt u) v t).sum := by
    induction l with
    | nil => simp [tri,total]
    | cons u l ih =>
      rw [List.map_cons,List.sum_cons,←ih,show total (u::l)=wt u+total l from rfl]
      simp only [tri,LV.mul_add,LV.add_mul];ac_rfl
  have two' (u : V I) (l : List (List I)) (t : V I) :
      tri x b u (total l) t=(l.map fun v => tri x b u (wt v) t).sum := by
    induction l with
    | nil => simp [tri,total]
    | cons v l ih =>
      rw [List.map_cons,List.sum_cons,←ih,show total (v::l)=wt v+total l from rfl]
      simp only [tri,LV.mul_add,LV.add_mul];ac_rfl
  have three (u v : V I) (l : List (List I)) :
      tri x b u v (total l)=(l.map fun t => tri x b u v (wt t)).sum := by
    induction l with
    | nil => simp [tri,total]
    | cons t l ih =>
      rw [List.map_cons,List.sum_cons,←ih,show total (t::l)=wt t+total l from rfl]
      simp only [tri,LV.mul_add];ac_rfl
  simp only [one,two',three]

def leadTest (x b : I) (o : List I) (u v t : List I) :=
  compL o (x::(u++b::(v++t))) + compL o (u++[b,x]++v++t)

lemma tri_cut (x b : I) (w o u v t : List I) :
    L o (select (x::b::w) (tri x b (wt u) (wt v) (wt t))) =
      cutTest w (leadTest x b o) u v t := by
  have g : (x::(u++b::(v++t))).Perm (x::b::(u++v++t)) := by
    rw [List.append_assoc];exact List.perm_middle.cons _
  have h : (u++[b,x]++v++t).Perm (x::b::(u++v++t)) := by
    have p := (List.perm_append_comm (l₁:=u) (l₂:=[b,x])).append_right v
    exact (p.append_right t).trans (by simpa only [List.cons_append,List.nil_append] using
      (List.Perm.swap x b (u++v++t)))
  have f (l : List I) (q : l.Perm (x::b::(u++v++t))) :
      L o (select (x::b::w) (wt l)) = if (u++v++t).Perm w then compL o l else 0 := by
    rw [select_wt]
    have k : l.Perm (x::b::w) ↔ (u++v++t).Perm w :=
      ⟨fun p => (q.symm.trans p).cons_inv.cons_inv,fun p => q.trans ((p.cons _).cons _)⟩
    rw [if_congr k rfl rfl];split <;> simp
  rw [tri,map_add,map_add,wt_wt,wt_wt,wt_wt,wt_wt,wt_wt,wt_wt,wt_wt,wt_wt,
    show [x]++u++[b]++v++t=x::(u++b::(v++t)) by simp,
    show u++[b]++[x]++v++t=u++[b,x]++v++t by simp,
    f _ g,f _ h]
  unfold cutTest leadTest
  split <;> simp

lemma tri_spread (x b : I) (o : List I) (nd : w.Nodup) :
    L o (select (x::b::w) (poly x b w)) = Scalar.spread w (positive (leadTest x b o)) := by
  change L o (select (x::b::w) (tri x b (total (Marks.subs w)) (total (Marks.subs w))
    (total (Marks.subs w)))) = _
  rw [tri_sum,←columns nd]
  simp only [map_list_sum,List.map_map,Function.comp_def,tri_cut]

end
end Br4.Cyclic.Scan

import RemoteJ

/-! Interchanging fresh separated insertion with a remote split. The two insertions commute at a third actor. -/
namespace Br4.LV
open Submodule Triples
noncomputable section
variable {I : Type} [DecidableEq I] {l w s t : List I} {x y z : I} {v : V I}
set_option maxHeartbeats 1100000

variable {a b c : I}

lemma Remote.sep_sub (r : Remote x y a b) (u : c≠a) (w : List I) (v : c≠b) :
    (LV.expand a b w).flatMap (around x y c) = LV.expand a b (w.flatMap (around x y c)) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    unfold LV.expand at *
    rw [List.flatMap_cons,List.flatMap_append,List.flatMap_cons (f:=around x y c) (x:=i),
      List.flatMap_append,ih]
    by_cases h : i=a
    · subst i;simp [around,block,u.symm,v.symm]
    by_cases e : i=c
    · subst i;simp [around,block,u,r.xa,r.ya]
    simp [around,block,h,e]

lemma Remote.sep_swap (r : Remote x y a b) (u : c≠a) (v : c≠b) (w : List I) :
    (w.map (Equiv.swap a b)).flatMap (around x y c)=
      (w.flatMap (around x y c)).map (Equiv.swap a b) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons,List.flatMap_cons,ih,List.flatMap_cons,List.map_append]
    by_cases h : i=c
    · subst i;simp [around,Equiv.swap_apply_of_ne_of_ne u v,
        Equiv.swap_apply_of_ne_of_ne r.xa r.xb,Equiv.swap_apply_of_ne_of_ne r.ya r.yb]
    have ne : Equiv.swap a b i≠c := by
      rw [←Equiv.swap_apply_of_ne_of_ne (a:=a) (b:=b) u v]
      exact (Equiv.swap a b).injective.ne h
    simp [around,h,ne]

lemma Remote.sep_phi (r : Remote x y a b) (u : c≠a) (e : c≠b) (v : V I) :
    phi a b (sep x y c v)=sep x y c (phi a b v) := by
  induction v using all_ind with
  | z => simp
  | a _ _ s t => rw [map_add,map_add,map_add,map_add,s,t]
  | m w =>
    rw [sep_wt,phi_wt,phi_wt,diff_wt,diff_wt,map_add,sep_wt,sep_wt,r.sep_swap u e,r.sep_sub u _ e]

lemma Remote.tau_front (r : Remote x y a b) (v : V I) :
    tau a b (front x y v)=front x y (tau a b v) := by
  have h := remote_front r v
  rw [diff_eq,diff_eq,map_add] at h
  exact (add_left_cancel h).symm

lemma fan_front (r : Remote x y a c) (d : Remote x y b c) (v : V I) :
    fan a b c (front x y v)=front x y (fan a b c v) := by
  rw [fan_eq,fan_eq,d.tau_front,r.tau_front,map_add,map_add]

omit [DecidableEq I] in
lemma TwoNew.longer (g : TwoNew x y (b::l)) (m : Third a b c l) :
    Third a b c (x::y::l) := by
  have d := (List.perm_middle (l₁:=[x,y]) (a:=b) (l₂:=l)).nodup_iff.mp g.clean
  have e := List.nodup_cons.mp d
  exact ⟨⟨e.2,by simp [m.ins.old],e.1⟩,
    ⟨e.2,by simp [m.both.left],by simp [m.both.right],m.both.ne⟩⟩

end
end Br4.LV

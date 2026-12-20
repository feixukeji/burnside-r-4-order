import ProfileLines
import EndTransport

/-! An intrinsic description of the candidate with a distinguished double. The root can be any of the other inputs. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

variable {L T : List (Slot A)} {c : C}

/-- A value of the representative in equation (pair). The list L
includes the root, and excludes both copies of the doubled letter. -/
def OneLine (a : A) (L : List (Slot A)) (c : C) : Prop :=
  ∃ (I : Type) (_h : DecidableEq I) (l : List I) (x y : I) (f : I → Slot A)
    (u : Slot A) (v : V I), TwoNew x y l ∧ f x=letter a ∧ f y=letter a ∧
    (u::l.map f).Perm L ∧ v ∈ words (x::y::l) ∧ ends x y v=1 ∧
      diff x y v ∈ Q (x::y::l) ∧ read e G u f v=c

variable {e G}
lemma OneLine.order (h : OneLine e G a L c) (q : L.Perm T) : OneLine e G a T c := by
  obtain ⟨I,inst,l,x,y,f,u,v,t,p,r,s,g,b,k,w⟩ := h
  exact ⟨I,inst,l,x,y,f,u,v,t,p,r,s.trans q,g,b,k,w⟩

lemma OneLine.mem (h : OneLine e G a L c) : c ∈ family e G (letter a::letter a::L) := by
  obtain ⟨I,inst,l,x,y,f,u,v,t,p,r,s,g,b,k,rfl⟩ := h
  have d := read_mem e G u f g
  rw [List.map_cons,List.map_cons,p,r] at d
  exact (family_perm e G ((List.perm_middle (l₁:=[letter a,letter a]) (a:=u)
    (l₂:=l.map f)).symm.trans ((s.cons _).cons _))).le d

lemma OneLine.root (h : OneLine e G a (u::L) c) :
    ∃ (I : Type) (_h : DecidableEq I) (l : List I) (x y : I) (f : I → Slot A)
      (v : V I), TwoNew x y l ∧ f x=letter a ∧ f y=letter a ∧
        (l.map f).Perm L ∧ v ∈ words (x::y::l) ∧ ends x y v=1 ∧
          diff x y v ∈ Q (x::y::l) ∧ read e G u f v=c := by
  obtain ⟨I,inst,l,x,y,f,r,v,t,p,q,s,g,b,k,w⟩ := h
  rcases List.mem_cons.mp (s.mem_iff.mpr List.mem_cons_self) with eq|m0
  · subst r
    exact ⟨I,inst,l,x,y,f,v,t,p,q,s.cons_inv,g,b,k,w⟩
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp m0
  have zz := t.apart _ m
  have mz : z∈x::y::l := by simp [m]
  have op : (l.map (assign f z r)).Perm L := by
    obtain ⟨d,h,rfl⟩ := List.mem_iff_append.mp m
    obtain ⟨b,c⟩ := lone t.nd
    rw [List.map_append,List.map_cons,assign_self,assign_off _ _ _ b,assign_off _ _ _ c]
    rw [List.map_append,List.map_cons] at s
    have i := ((List.perm_middle.symm.cons r).trans s)
    exact List.perm_middle.trans (((List.Perm.swap _ _ _).trans i).cons_inv)
  exact ⟨I,inst,l,x,y,assign f z r,rot z v,t,by simp [assign,zz.1.symm,p],
    by simp [assign,zz.2.symm,q],op,rot_words g _,(t.pair.end_rotate g mz zz.1 zz.2).trans b,
    by rw [t.pair.rot_diff g mz zz.1 zz.2];exact rot_Q t.clean mz k,
    (reroot e G f r t.clean mz g).symm.trans w⟩

end
end Br4.Fold

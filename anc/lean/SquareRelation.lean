import RerootForm

/-! After identification, the modified insertion is zero and
consecutive insertion evaluates as a square. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [DecidableEq I] [Group A] [AddCommGroup C] [Module F C]
variable {s t l : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C) (u : Slot A)
set_option maxHeartbeats 1100000

lemma modified_at (p : f x=letter a) (q : f y=letter a) (b : 2≤l.length)
    (nd : l.Nodup) (m : (s++z::t).Perm l) :
    read e G u f (modify x y z (wt (s++z::t)))=0 := by
  obtain ⟨left,right⟩ := lone (m.nodup_iff.mpr nd)
  have ok : t.map f≠[] ∨ ∃ i, (applyList e u (s.map f)).idx=i+1 ∧
      (applyList e u (s.map f)).val ∈ Burnside.L A (i+1) := by
    by_cases k : t=[]
    · subst t
      right
      apply PairSpaces.bracket_prefix e
      have h := m.length_eq; simp at h
      intro eq
      have g := List.map_eq_nil_iff.mp eq
      rw [g,List.length_nil] at h;omega
    exact .inl (by simpa)
  have h := congrArg Multiplicative.toAdd (three_zero e G (applyList e u (s.map f)) (f z) a (t.map f) ok)
  rw [mod_at x y left right,map_add,map_add,read_wt,read_wt,read_wt]
  simp only [List.map_append,List.map_cons,p,q,appendValue]
  unfold value
  rw [_root_.add_comm _ (G.read e _ (letter a::letter a::_::_)).toAdd]
  exact h

theorem modified (p : f x=letter a) (q : f y=letter a) (b : 2≤l.length)
    (nd : l.Nodup) (mz : z∈l) (m : v ∈ words l) :
    read e G u f (modify x y z v)=0 := by
  refine zero_on (f:=(read e G u f).comp (modify x y z)) m ?_
  intro w k
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (k.mem_iff.mpr mz)
  exact modified_at e G u p q b nd k

lemma join_read (h : Insertion x y l) (p : f x=letter a) (q : f y=letter a)
    (m : v ∈ words l) :
    read e G u f (j x y v)=read e G u (assign f x (square a)) v := by
  refine eq_on (f:=(read e G u f).comp (j x y)) m ?_
  intro w k
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (k.mem_iff.mpr h.old)
  obtain ⟨left,right⟩ := lone (k.nodup_iff.mpr h.nd)
  rw [LinearMap.comp_apply,j_wt,h.expand_at k,read_wt,read_wt,
    List.map_append,List.map_append,List.map_cons,List.map_cons,List.map_cons,p,q,
    assign_off _ _ _ left,assign_off _ _ _ right,assign_self,appendValue,appendValue]
  exact congrArg Multiplicative.toAdd (Forms.sq e G _ _ _).symm

theorem join_hidden (h : Insertion x y l) (p : f x=letter a) (q : f y=letter a)
    (big : 4≤l.length) (m : v ∈ Q l) : read e G u f (j x y v)=0 := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp h.old
  have k : (x::(s++t)).Perm (s++x::t) := List.perm_middle.symm
  have g := (List.Perm.swap _ _ _).trans (k.cons y)
  have pair : TwoNew x y (s++t) := ⟨g.nodup_iff.mpr h.pair.nd⟩
  have len : 3 ≤ (s++t).length := by simp at big ⊢;omega
  obtain ⟨z,mz⟩ := List.exists_mem_of_ne_nil (s++t) (by rintro e;rw [e] at len;contradiction)
  have ok := kills_baseS e G (u:=u) (p.trans q.symm) pair.clean
  rcases pair.join_Q len mz ((Q_perm k).ge m) with d|d
  · exact ok d
  rw [compare_mod d ok]
  exact modified e G u p q (by omega) pair.nd mz (cubic_words _)

end
end Br4.Fold

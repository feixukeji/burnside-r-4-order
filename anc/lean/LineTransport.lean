import OneLine

/-! Aligning the labels, including the root, proves uniqueness for arbitrary remaining slot assignments. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

variable {J : Type}

lemma fill (j : J) (d : l.Nodup) (r : List J) (h : l.length=r.length) :
    ∃ g : I → J, l.map g=r := by
  classical
  induction l generalizing r with
  | nil =>
    have k : r=[] := List.length_eq_zero_iff.mp h.symm
    exact ⟨fun _ => j,k.symm⟩
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      obtain ⟨g,t⟩ := ih (List.nodup_cons.mp d).2 _ (by simpa using h)
      let f : I → J := fun i => if i=a then b else g i
      have e : l.map f=l.map g := by
        apply List.map_congr_left
        intro i m
        exact if_neg (fun eq : i=a => (List.nodup_cons.mp d).1 (eq ▸ m))
      exact ⟨f,by rw [List.map_cons,e,t];simp [f]⟩

lemma unmap {L : List J} {f : I→J} (k : L.Perm (l.map f)) :
    ∃ r : List I, r.Perm l ∧ r.map f=L := by
  have b := List.mem_permutations.mpr k
  rw [←List.map_permutations] at b
  obtain ⟨r,h,e⟩ := List.mem_map.mp b
  exact ⟨r,List.mem_permutations.mp h,e⟩

variable {e G} {L : List (Slot A)} {c c' : C}
variable [DecidableEq I]

lemma OneLine.put (h : OneLine e G a (u::L) c) (p : TwoNew x y l)
    (f₁ : f x=letter a) (f₂ : f y=letter a) (k : (l.map f).Perm L) :
    ∃ v ∈ words (x::y::l), ends x y v=1 ∧ diff x y v ∈ Q (x::y::l) ∧ read e G u f v=c := by
  obtain ⟨J,inst,w,i,j,r,v,d,r₁,r₂,o,m,b,z,e₀⟩ := h.root
  obtain ⟨t,pt,ht⟩ := unmap (o.trans k.symm)
  have a := congrArg List.length ht
  rw [List.length_map,List.length_map] at a
  obtain ⟨g,eq⟩ := fill x d.clean (x::y::t) (by simp [a])
  have q : ((i::j::w).map g).Perm (x::y::l) := by rw [eq];exact (pt.cons _).cons _
  have n := q.nodup_iff.mpr p.clean
  have v₀ := rename_mem g m
  obtain ⟨h₁,h₂⟩ := d.pair.rename_rules n m
  have b₁ : ((i::j::w).map g).map f=(i::j::w).map r := by simp [eq,ht,f₁,f₂,r₁,r₂]
  rw [List.map_map] at b₁
  rw [List.map_cons,List.map_cons,List.cons.injEq,List.cons.injEq] at eq
  rw [eq.1,eq.2.1] at h₁ h₂
  refine ⟨_,(words_perm q).le v₀,h₁.trans b,?_,?_⟩
  · rw [h₂];exact (Q_perm q).le (rename_Q z g)
  rw [read_rename]
  exact (read_eq e G m (List.map_inj_left.mp b₁)).trans e₀

omit [DecidableEq I] in
theorem OneLine.unique (h : OneLine e G a L c) (m : OneLine e G a L c') (b : 4≤L.length) :
    c=c' := by
  obtain ⟨J,inst,l,x,y,f,u,v,d,r₁,r₂,o,n,j,z,rfl⟩ := h
  obtain ⟨w,mw,k,t,rfl⟩ := (m.order o.symm).put d r₁ r₂ (.refl _)
  have len := o.length_eq
  rw [List.length_cons,List.length_map] at len
  exact last_choice e G d.pair r₁ r₂ (by simp;omega) n mw (j.trans k.symm) z t

end
end Br4.Fold

import CutChange

/-! Inserting the two smallest actors consecutively preserves B
and adds B to L, with the merged actor least in the shorter list. -/
namespace Br4.Compare
open LV
noncomputable section
variable {I : Type} [DecidableEq I] {s t o w : List I} {x y : I} {v : V I}
set_option maxHeartbeats 1200000

lemma two_ends (z : I) (r : List I) (a d : I) (m : (a::r++[d]).Perm (z::o)) :
    ∃ i ∈ o, i=a ∨ i=d := by
  by_cases h : a=z
  · subst a
    exact ⟨d,m.cons_inv.mem_iff.mp (by simp),.inr rfl⟩
  exact ⟨a,(List.mem_cons.mp (m.mem_iff.mp (by simp))).resolve_left h,.inl rfl⟩

lemma ignore_single (x : I) (q : w.Perm (x::o)) (big : 1 ≤ o.length) (r : List I) :
    compB (o++r) w = compB o w ∧ compL (o++r) w=compL o w := by
  obtain ⟨a,s,d,rfl⟩ := outside (w:=w) (by rw [q.length_eq,List.length_cons];omega)
  obtain ⟨k,h,e⟩ := two_ends x s a d q
  exact ⟨ignoreB ⟨k,h,e⟩ _ _,ignoreL a d _ _ fun _ _ _ => ⟨k,h,e.imp_right (fun g => .inr (.inr g))⟩⟩

lemma insert_basic (h : TwoNew x y o) (q : (s++t).Perm o) (big : 2 ≤ o.length) :
    compB o (s++x::y::t) = compB o (s++x::t) ∧
    compL o (s++x::y::t) = compL o (s++x::t) + compB o (s++x::t) ∧
    ∃ a d w, s++x::y::t=a::w++[d] ∧ (a∈o ∨ d∈o) := by
  have u := h.fresh.left
  have v := h.fresh.right
  have miss := win_miss u v
  have len := q.length_eq
  rw [List.length_append] at len
  by_cases tin : t=[]
  · subst t
    rw [List.length_nil] at len
    obtain ⟨a,r,d,rfl⟩ := outside (w:=s) (by omega)
    have a0 := q.mem_iff.mp (show a ∈ a::r++[d]++[] by simp)
    have k : win [a] [x] o=1 :=
      only_left ⟨a,a0,by simp⟩ (fun j hj => by simp [(miss _ hj).1])
    have g : win [a] [y] o=1 :=
      only_left ⟨a,a0,by simp⟩ (fun j hj => by simp [(miss _ hj).2])
    have z : win [a,d] [x,y] o=1 :=
      only_left ⟨a,a0,by simp⟩ (fun j hj => by simp [(miss _ hj).1,(miss _ hj).2])
    have eq : a::r++[d]++[x,y] = (a::(r++[d,x]))++[y] := by simp
    rw [eq,show a::r++[d]++[x] = (a::(r++[d]))++[x] by simp,
      B_eq,B_eq,L_eq,L_eq,cuts_back,z,change_right u v,k,g]
    exact ⟨rfl,rfl,a,y,_,rfl,.inl a0⟩
  obtain ⟨t,d,rfl⟩ : ∃ r d, t=r++[d] := by
    exact ⟨_,_,(List.dropLast_append_getLast tin).symm⟩
  have kd := q.mem_iff.mp (show d ∈ s++(t++[d]) by simp)
  cases s with
  | nil =>
    rw [List.nil_append,List.nil_append]
    obtain ⟨b,t,rfl⟩ := List.exists_cons_of_ne_nil (show t≠[] by intro r;subst t;simp at len;omega)
    have e : win [x] [d] o=0 :=
      only_right (fun j hj => by simp [(miss _ hj).1]) ⟨d,kd,by simp⟩
    have z : win [x,y] [b,d] o=0 :=
      only_right (fun j hj => by simp [(miss _ hj).1,(miss _ hj).2]) ⟨d,kd,by simp⟩
    have m : x::y::((b::t)++[d]) = (x::y::b::t)++[d] := rfl
    have n : x::((b::t)++[d]) = (x::b::t)++[d] := rfl
    rw [m,n,B_eq,B_eq,L_eq,L_eq,cuts_front,z,zero_add,e,add_zero]
    exact ⟨rfl,rfl,x,d,_,rfl,.inr kd⟩
  | cons a s =>
    have e : a::s++x::y::(t++[d]) = (a::(s++x::y::t))++[d] := by simp
    have k : a::s++x::(t++[d]) = (a::(s++x::t))++[d] := by simp
    rw [e,k,B_eq,B_eq,L_eq,L_eq,change_middle u v]
    exact ⟨rfl,rfl,a,d,_,rfl,.inr kd⟩

lemma insert_test (h : TwoNew x y o) (q : w.Perm (x::o)) (big : 2 ≤ o.length) :
    compB (o++[x,y]) (expand x y w)=compB (o++[x]) w ∧
    compL (o++[x,y]) (expand x y w)=compL (o++[x]) w + compB (o++[x]) w := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr List.mem_cons_self)
  obtain ⟨k,g,⟨a,d,r,e,m⟩⟩ := insert_basic h (List.perm_middle.symm.trans q).cons_inv big
  have src := ignore_single x q (by omega) [x]
  have b : ∃ i ∈ o, i=a ∨ i=d := m.elim (fun p => ⟨a,p,.inl rfl⟩) (fun p => ⟨d,p,.inr rfl⟩)
  have c := ignoreL (o:=o) a d r [x,y] (fun _ _ _ => by
    obtain ⟨i,t,s⟩ := b;exact ⟨_,t,s.imp_right (fun g => .inr (.inr g))⟩)
  rw [h.insert.expand_at q,src.1,src.2,e,ignoreB b,c,←e,k,g]
  exact ⟨rfl,rfl⟩

theorem insert_read (h : TwoNew x y o) (m : v ∈ words (x::o)) (big : 2 ≤ o.length) :
    B (o++[x,y]) (j x y v)=B (o++[x]) v ∧
    L (o++[x,y]) (j x y v)=L (o++[x]) v+B (o++[x]) v := by
  constructor
  · refine eq_on (f:=(B _).comp (j x y)) m ?_
    intro w q;rw [LinearMap.comp_apply,j_wt,B_word,B_word]
    exact (insert_test h q big).1
  · refine eq_on (f:=(L _).comp (j x y)) (g:=L _ + B _) m ?_
    intro w q;rw [LinearMap.comp_apply,LinearMap.add_apply,j_wt,L_word,L_word,B_word]
    exact (insert_test h q big).2

end
end Br4.Compare

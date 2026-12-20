import WitnessLists

/-! In the quadratic terms one endpoint always has one of the
three highest priorities. Reversing the undistinguished block has
no effect on those comparisons. -/
namespace Br4.Compare
open LV
noncomputable section
variable {I : Type} [DecidableEq I] {x t z : I} {l o w s r : List I}
set_option maxHeartbeats 1400000

def pair (o : List I) := (B o).prod (L o)
lemma pair_apply (o : List I) (v : V I) : pair o v=(B o v,L o v) := rfl
lemma pair_word (o w : List I) : pair o (wt w)=(compB o w,compL o w) := by
  rw [pair_apply,B_word,L_word]

lemma partial_map (g : I → I) (f : ∀ a∈o, ∀ i, g i=a ↔ i=a) (w : List I) :
    pair o (wt (w.map g))=pair o (wt w) := by
  have eq (s t : List I) : win (s.map g) (t.map g) o=win s t o := by
    apply win_congr
    intro i hi
    simp [f i hi]
  rw [pair_word,pair_word]
  by_cases n : 2≤w.length
  · obtain ⟨a,r,d,rfl⟩ := outside n
    rw [List.map_append,List.map_cons,List.map_singleton,
      B_eq,B_eq,L_eq,L_eq,cuts,cuts,edges_map,List.map_map]
    apply Prod.ext
    · exact eq [a] [d]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨b,c⟩ _
    exact eq [a,b] [c,d]
  match w with
  | [] | [_] => rfl
  | _::_::_ => simp at n

lemma priority (p : ∃ a s d, w=a::s++[d] ∧ (a∈o ∨ d∈o)) (r : List I) :
    pair (o++r) (wt w)=pair o (wt w) := by
  obtain ⟨a,s,d,rfl,m⟩ := p
  have b : ∃ i ∈ o, i=a ∨ i=d :=
    m.elim (fun p => ⟨a,p,.inl rfl⟩) (fun p => ⟨d,p,.inr rfl⟩)
  rw [pair_word,pair_word,ignoreB b,ignoreL _ _ _ (o:=o) _ (fun _ _ _ => by
    obtain ⟨i,k,e⟩ := b;exact ⟨i,k,e.imp_right (fun f => .inr (.inr f))⟩)]

omit [DecidableEq I] in
lemma anchor (k : s++r ⊆ o) (pos : 2 ≤ s.length+r.length) (w : List I) :
    ∃ a v d, s++w++r=a::v++[d] ∧ (a∈o ∨ d∈o) := by
  have big : 2 ≤ (s++w++r).length := by simp;omega
  obtain ⟨a,v,d,e⟩ := outside big
  refine ⟨a,v,d,e,?_⟩
  by_cases off : r=[]
  · subst r
    have ne : s≠[] := by intro p;simp [p] at pos
    obtain ⟨i,s,rfl⟩ := List.exists_cons_of_ne_nil ne
    simp only [List.cons_append,List.append_nil,List.cons.injEq] at e
    left;rw [←e.1];exact k (by simp)
  · obtain ⟨t,i,rfl⟩ : ∃ t i, r=t++[i] := ⟨_,_,(List.dropLast_append_getLast off).symm⟩
    have g := congrArg List.getLast? e
    have last (s : List I) (x : I) : (s++[x]).getLast? = some x := by rw [List.getLast?_append];rfl
    rw [←List.append_assoc,last,last] at g
    have di : i=d := Option.some.inj g
    right;rw [←di];exact k (by simp)

lemma same_frame (m : o.Disjoint w) (ne : w≠[]) (k : s++r ⊆ o)
    (pos : 2 ≤ s.length+r.length) (p : List I) :
    pair (o++p) (frame s r (wt w))=pair (o++p) (frame s r (wt w.reverse)) := by
  let u := w.head ne
  have h : u∈w := List.head_mem ne
  let g := fun i => if i∈o then i else u
  have fixed : ∀ a∈o, ∀ i, g i=a ↔ i=a := by
    intro a ha i
    have e : u≠a := fun r => m ha (r ▸ h)
    unfold g;split <;> grind
  have eq (l : List I) (hl : l.Perm w) : l.map g = List.replicate w.length u := by
    rw [←hl.length_eq,←List.map_const']
    apply List.map_congr_left
    exact fun _ m' => if_neg (fun k => m k (hl.mem_iff.mp m'))
  rw [frame_wt,frame_wt,priority (anchor k pos w),priority (anchor k pos w.reverse),
    ←partial_map g fixed (s++w++r),←partial_map g fixed (s++w.reverse++r),
    List.map_append,List.map_append,List.map_append,List.map_append,
    eq _ (.refl _),eq _ (List.reverse_perm _)]

theorem extra_same (m : [z,t,x].Disjoint w) (ne : w≠[]) :
    pair (z::t::x::w) (linearExtra x z t (wt w)) =
    pair (z::t::x::w) (linearExtra x z t (wt w.reverse)) := by
  have k {s r : List I} (h : s++r ⊆ [z,t,x]) (p : 2 ≤ s.length+r.length) :=
    same_frame m ne h p w
  change pair ([z,t,x]++w) _ = pair ([z,t,x]++w) _
  simp only [linearExtra,map_add]
  rw [k (s:=[x,t]) (r:=[z]) (by simp) (by simp),k (s:=[x,t,z]) (r:=[]) (by simp) (by simp),
    k (s:=[z,x,t]) (r:=[]) (by simp) (by simp),k (s:=[]) (r:=[z,t,x]) (by simp) (by simp),
    k (s:=[z]) (r:=[t,x]) (by simp) (by simp),k (s:=[]) (r:=[t,x,z]) (by simp) (by simp)]

end
end Br4.Compare

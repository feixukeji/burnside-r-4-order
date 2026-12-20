import OrderIndependence

/-! A proper context fixes an outside position. Choosing that actor
first in the order reduces both comparisons to constants. -/
namespace Br4.Compare
open LV Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y a d : I} {w s t l o : List I} {u : V I}
set_option maxHeartbeats 1100000

lemma constant (w : List I) (n : w.Nodup) (c : F) :
    ((Marks.shuffles w).map (fun _ => c)).sum = 0 := by
  rcases cases₂ c with rfl|rfl
  · simp
  rw [Scalar.shuffle_sum _ n,←Scalar.use_exact]
  have eq : Scalar.onto (fun _ : List I => 1) = Scalar.filled false false false := by
    funext a b c; simp [Scalar.onto,Scalar.filled]
  rw [eq,Scalar.use_once,(Scalar.parity_counts _).1]

lemma fixed_row (nd : (s++w++t).Nodup) (f : LV.Test I) (b : F)
    (e : ∀ v, v.Perm w → f (wt (s++v++t))=b) : f (LV.row s w t)=0 := by
  rw [read_row_sum]
  exact (congrArg List.sum (List.map_congr_left
    (fun _ m => e _ (Marks.shuffle_perm m)))).trans (constant w (nodup_inner nd) b)

omit [DecidableEq I] in
lemma peel_first {v : List I} (n : 2 ≤ (x::v).length) : ∃ w d, x::v=x::w++[d] := by
  have h : v≠[] := by intro e;simp [e] at n
  exact ⟨_,_,by rw [List.cons_append,List.dropLast_append_getLast h]⟩

lemma priority_left (x : I) (s : List I) (n : 2 ≤ (x::w).length) :
    B (x::s) (wt (x::w))=1 ∧ L (x::s) (wt (x::w))=((x::w).length-3 : ℕ) := by
  obtain ⟨u,d,e⟩ := peel_first n
  rw [e,B_word,L_word,B_eq,L_eq]
  have h (i : I×I) : win [x,i.1] [i.2,d] (x::s) = 1 := by simp [win]
  simp only [cuts,h]
  simp [win,edge_length,List.sum_replicate]

lemma priority_right (s : List I) (nd : (a::w++[d]).Nodup) :
    B (d::s) (wt (a::w++[d]))=0 ∧ L (d::s) (wt (a::w++[d]))=0 := by
  rw [B_word,L_word,B_eq,L_eq]
  have ne := ends_ne nd
  refine ⟨by simp [win,ne.symm],List.sum_eq_zero ?_⟩
  intro y hy
  obtain ⟨⟨i,j⟩,m,rfl⟩ := List.mem_map.mp hy
  have n := edge_local nd m
  have v : d≠i := by intro g;subst d;simp at n
  simp [win,ne.symm,v]

lemma proper_row (nd : (s++w++t).Nodup) (len : 2 ≤ (s++w++t).length) (ctx : s≠[] ∨ t≠[]) :
    B (s++w++t) (LV.row s w t)=0 ∧ L (s++w++t) (LV.row s w t)=0 := by
  rcases ctx with h|h
  · obtain ⟨x,r,rfl⟩ := List.exists_cons_of_ne_nil h
    have z (v : List I) (p : v.Perm w) :
        B (x::r++w++t) (wt (x::r++v++t))=1 ∧
        L (x::r++w++t) (wt (x::r++v++t))=((x::r++w++t).length-3 : ℕ) := by
      have e := ((p.append_left (x::r)).append_right t).length_eq
      rw [←e]
      simpa only [List.cons_append] using priority_left (w:=r++v++t) x (r++w++t)
        (by simpa only [List.cons_append] using (len.trans_eq e.symm))
    exact ⟨fixed_row nd _ 1 (fun v p => (z v p).1),fixed_row nd _ _ (fun v p => (z v p).2)⟩
  · obtain ⟨r,d,rfl⟩ : ∃ r d, t=r++[d] := ⟨_,_,(List.dropLast_append_getLast h).symm⟩
    have p : (d::(s++w++r)).Perm (s++w++(r++[d])) := by
      simpa using (List.perm_append_singleton d (s++w++r)).symm
    have g := on_Q nd (rel_Q nd (row_mem (s:=s) (w:=w) (t:=r++[d]) (.refl _))) p
    rw [g.1,g.2]
    have z (v : List I) (q : v.Perm w) :
        B (d::(s++w++r)) (wt (s++v++(r++[d])))=0 ∧
        L (d::(s++w++r)) (wt (s++v++(r++[d])))=0 := by
      have n := ((q.append_left s).append_right (r++[d])).nodup_iff.mpr nd
      have ne : s++v++r≠[] := by
        intro e
        simp only [List.length_append,←q.length_eq] at len
        have := congrArg List.length e
        simp only [List.length_append,List.length_nil,List.length_singleton] at this len;omega
      obtain ⟨a,l,e⟩ := List.exists_cons_of_ne_nil ne
      rw [←List.append_assoc,e]
      rw [←List.append_assoc,e] at n
      exact priority_right _ n
    exact ⟨fixed_row nd _ 0 (fun v q => (z v q).1),fixed_row nd _ 0 (fun v q => (z v q).2)⟩

lemma proper_zero (nd : l.Nodup) (big : 2 ≤ l.length) (m : u ∈ proper l) :
    B l u=0 ∧ L l u=0 := by
  refine span_ind (p:=fun v => B l v=0 ∧ L l v=0) m (by simp) ?_ ?_
  · rintro _ ⟨s,w,t,q,h,rfl⟩
    have g := on_Q nd (rel_Q nd (row_mem q)) q
    rw [g.1,g.2]
    exact proper_row (q.nodup_iff.mpr nd) (by rw [q.length_eq];exact big) h
  · rintro a b _ _ ⟨p,q⟩ ⟨r,t⟩
    rw [map_add,map_add,p,q,r,t,add_zero];exact ⟨rfl,rfl⟩

end
end Br4.Compare

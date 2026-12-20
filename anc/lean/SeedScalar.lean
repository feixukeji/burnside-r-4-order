import SeedColumns

/-! Choose the two special labels first, then use ordinary labels in
reverse order. The mixed comparison is zero when the ordinary length
is congruent to two modulo four. -/
namespace Br4.Cyclic.Scan
open LV Compare
noncomputable section
variable {I : Type} [DecidableEq I] {p : I → ℕ} {a b x d y : I} {s t u w : List I}
set_option maxHeartbeats 1900000

def priority (x b : I) (w : List I) := x::b::w.reverse

omit [DecidableEq I] in
lemma priority_perm (x b : I) (w : List I) : (priority x b w).Perm (x::b::w) :=
  ((List.reverse_perm _).cons _).cons _

omit [DecidableEq I] in
lemma priority_order (ori : asc p (w++[b,x])) :
    (priority x b w).Pairwise (fun a b => p a > p b) := by
  rw [show priority x b w = (w++[b,x]).reverse by simp [priority],List.pairwise_reverse]
  exact ori

lemma value_word (nd : (x::b::w).Nodup) (ori : asc p (w++[b,x]))
    (A : (a::s).Sublist w) (B : (y::t).Sublist w) (C : (u++[d]).Sublist w)
    (q : ((a::s)++(y::t)++(u++[d])).Perm w) :
    leadTest x b (priority x b w) (a::s) (y::t) (u++[d]) =
      ((w.length+2-3 : ℕ) : F) + value (record p (a::s) (y::t) (u++[d])) := by
  have p₀ := priority_perm x b w
  have perm : ((a::s)++[b,x]++(y::t)++(u++[d])).Perm (priority x b w) := by
    have k := ((List.perm_append_comm (l₁:=a::s) (l₂:=[b,x])).append_right (y::t)).append_right (u++[d])
    refine k.trans ?_
    simp only [List.cons_append,List.nil_append]
    exact ((q.cons _).cons _).trans ((List.Perm.swap x b w).trans p₀.symm)
  have high (j : I) (m : j∈w) : p j < p x := (List.pairwise_append.mp ori).2.2 j m x (by simp)
  have o := (List.pairwise_append.mp ori).1
  have g := score (priority_order ori) (p₀.nodup_iff.mpr nd)
    (show asc p ((a::s)++[b,x]) from List.Pairwise.sublist (A.append_right _) ori)
    (show asc p (y::t) from List.Pairwise.sublist B o)
    (show asc p (u++[d]) from List.Pairwise.sublist C o)
    (high _ (B.subset List.mem_cons_self)) (high _ (C.subset (by simp))) perm
  let tail := (a::s)++b::((y::t)++(u++[d]))
  have len : (x::tail).length=w.length+2 := by
    have k := q.length_eq
    simp only [tail,List.length_append,List.length_cons] at k ⊢;omega
  have h := (priority_left x (b::w.reverse) (w:=tail) (by omega)).2
  rw [L_word,len] at h
  rw [leadTest,g]
  exact congrArg (· + _) h

lemma scan_total (nd : (x::b::w).Nodup) (ori : asc p (w++[b,x])) :
    Scalar.spread w (positive (leadTest x b (priority x b w))) = run w.length empty := by
  let K : F := (w.length+2-3 : ℕ)
  let f : Scalar.Test I := Scalar.onto (fun _ => K)
  let g : Scalar.Test I := fun a b c => value (record p a b c)
  have n := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  have z : Scalar.spread w f = 0 :=
    (Scalar.shuffle_sum w n (fun _ => K)).symm.trans (constant w n K)
  have k : Scalar.spread w g = run w.length empty := by
    have t := spread_record p w (List.pairwise_append.mp ori).1 [] [] []
      (by intro a _;simp [lower])
    exact t
  rw [←k,←zero_add (Scalar.spread w g),←z,←spread_plus]
  apply spread_order
  intro A B C ha hb hc q
  by_cases e : A=[]
  · subst A;simp [positive,f,Scalar.onto,g,value,record,seen]
  by_cases t : B=[]
  · subst B;simp [positive,f,Scalar.onto,g,value,record,seen]
  by_cases l : C=[]
  · subst C;simp [positive,f,Scalar.onto,g,value,record,seen]
  obtain ⟨a,s,rfl⟩ := List.exists_cons_of_ne_nil e
  obtain ⟨y,t,rfl⟩ := List.exists_cons_of_ne_nil t
  obtain ⟨u,d,rfl⟩ : ∃ u d, C=u++[d] := ⟨_,_,(List.dropLast_append_getLast l).symm⟩
  have v : (u++[d]).isEmpty=false := by cases u <;> rfl
  simp only [positive,f,g,Scalar.onto,List.isEmpty_cons,v,Bool.false_or,Bool.false_eq_true,
    if_false]
  exact value_word nd ori ha hb hc q

theorem vanish (nd : (x::b::w).Nodup) (res : w.length%4=2) :
    Compare.L (x::b::w) (select (x::b::w) (poly x b w))=0 := by
  obtain ⟨o,hw⟩ := List.nodup_cons.mp nd
  obtain ⟨n,c⟩ := List.nodup_cons.mp hw
  have h := poly_Q nd List.mem_cons_self
    (show x≠b from fun g => o (List.mem_cons.mpr (.inl g)))
    (show x∉w from fun g => o (List.mem_cons_of_mem _ g))
  obtain ⟨p,a⟩ := number (show (w++[b,x]).Nodup by
    rw [←List.nodup_reverse];simpa using nd)
  rw [(on_Q nd h (priority_perm _ _ _)).2,tri_spread _ _ _ c,scan_total nd a,zero _ res]

end
end Br4.Cyclic.Scan

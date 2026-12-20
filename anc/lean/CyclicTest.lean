import MarkedSix

/-! A scalar test which vanishes on cyclic differences is a trace.
On a nonempty squarefree support the trace vanishes on all squares.
The six-term identity then treats products of Lie monomials. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {l s t : List I} {g : Test I} {u : V I}
set_option maxHeartbeats 900000

def Trace (f : Test I) := ∀ a b, f (a⊙b)=f (b⊙a)

lemma trace_of (h : cycles l ≤ LinearMap.ker g) : Trace (applyTo (trim l g)) := by
  let f := applyTo (trim l g)
  have k (w : List I) (z : I) : f (wt (w++[z])) = f (wt (z::w)) := by
    by_cases q : (w++[z]).Perm l
    · have a := LinearMap.mem_ker.mp (h (show wt _+wt _ ∈ cycles l from subset_span ⟨w,z,q,rfl⟩))
      rw [map_add,add_zero_iff] at a
      rw [show f _ = _ from trimmed (atom q) g,
        show f _ = _ from trimmed (atom ((List.perm_append_singleton z w).symm.trans q)) g]
      exact a
    have off : ¬(z::w).Perm l := fun p => q ((List.perm_append_singleton z w).trans p)
    simp [f,trim,q,off]
  have r (a b : List I) : f (wt (a++b))=f (wt (b++a)) := by
    induction b using List.reverseRecOn generalizing a with
    | nil => simp
    | append_singleton b i ih =>
      rw [←List.append_assoc,k,←List.cons_append,ih,List.append_assoc,List.singleton_append]
  intro v w
  change f _=f _
  induction v using all_ind with
  | z => simp
  | a _ _ h j => rw [add_mul,mul_add,map_add,map_add,h,j]
  | m s =>
    induction w using all_ind with
    | z => simp
    | a _ _ h j => rw [mul_add,add_mul,map_add,map_add,h,j]
    | m t => rw [wt_wt,wt_wt,r]

lemma trace_square (nd : l.Nodup) (n : l≠[]) (h : cycles l ≤ LinearMap.ker g) (v : V I) :
    applyTo (trim l g) (v⊙v)=0 := by
  induction v using all_ind with
  | z => simp
  | m w =>
    have off : ¬ (w++w).Perm l := by
      intro q
      cases w with
      | nil => exact n (List.perm_nil.mp q.symm)
      | cons a w =>
        exact (List.nodup_append.mp (q.nodup_iff.mpr nd)).2.2 _ List.mem_cons_self _
          List.mem_cons_self rfl
    rw [wt_wt,app_wt,trim,if_neg off]
  | a v w a b =>
    rw [add_mul,mul_add,mul_add,map_add,map_add,map_add,a,b,zero_add,add_zero,trace_of h v w,two]

lemma trace_reverse (nd : l.Nodup) (n : l≠[]) (h : cycles l ≤ LinearMap.ker g)
    (k : rel l ≤ LinearMap.ker g) (v : V I) : applyTo (trim l g) (v+rev v)=0 := by
  refine inc_spans (fun a => applyTo (trim l g) (a+rev a)=0) (by simp) ?_ ?_ ?_ v
  · intro a b p q
    rw [map_add rev,add_add_add_comm,map_add,p,q,zero_add]
  · simp [two]
  · intro w
    have e : applyTo (trim l g) (inc w.reverse) = applyTo (trim l g) (inc w+inc w⊙inc w) :=
      reverse_inc w (reader nd k)
    rw [rev_inc,map_add,e,map_add,trace_square nd n h,add_zero,two]

omit [DecidableEq I] in
lemma trace_six (h : Trace g) (a b c : V I) :
    g (LV.symm a b c)=g (lie a b ⊙ c) := by
  have r (a b c : V I) : g (a⊙b⊙c) = g (c⊙a⊙b) := by rw [h,←mul_assoc]
  simp only [LV.symm,lie,add_mul,map_add (g)]
  rw [r a c b,r b c a,r c a b,r c b a,r b c a,r a c b]
  have eq (x y : F) : x+y+y+x+x+y=x+y := by
    rw [_root_.add_assoc x y y,two,add_zero,two,zero_add]
  exact eq _ _

lemma trace_pair (nd : l.Nodup) (h : cycles l ≤ LinearMap.ker g)
    (k : rel l ≤ LinearMap.ker g) (x y : I) (s t : List I) (n : s ≠ []) :
    applyTo (trim l g) (dyn x (wt s)⊙dyn y (wt t))=0 := by
  obtain ⟨r,b,rfl⟩ : ∃ r b, s=r++[b] := ⟨_,_,(List.dropLast_append_getLast n).symm⟩
  have e := op_zero_iff.mp (three_dyn x b y r [] t) (reader nd k)
  change applyTo (trim l g) _ = applyTo (trim l g) _ at e
  rw [map_zero,trace_six (trace_of h)] at e
  have a : dyn x (wt (r++[b])) = lie (dyn x (wt r)) (dyn b (wt [])) := by
    rw [dyn,ad_wt,act_last,ad_wt,dyn,ad_wt,act_nil]
  rw [a];exact e

end
end Br4.LV

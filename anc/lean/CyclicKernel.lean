import CyclicTest

/-! Two consequences of the containment in J. The common kernel is
cyclic modulo ordinary relations. Its adjoint is given by the two
outer multiplications, with one branch reversed. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {l : List I} {u : V I}
set_option maxHeartbeats 1050000

omit [DecidableEq I] in
lemma choose_pair (n : l.Nodup) (big : 2 ≤ l.length) : ∃ x y, Pair x y l := by
  match l with
  | [] | [_] => simp at big
  | x::y::t =>
    exact ⟨x,y,n,List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,
      fun e => (List.nodup_cons.mp n).1 (by simp [e])⟩

lemma InJ.parts (h : InJ l) (n : l.Nodup) (big : 2 ≤ l.length) :
    Q l ≤ rel l ⊔ endParts l := by
  obtain ⟨x,y,p⟩ := choose_pair n big
  exact p.at_ends (h _ _ p)

omit [DecidableEq I] in
lemma branches_le {d : Submodule F (V I)}
    (h : ∀ x y s t, ((x::s)++y::t).Perm l → dyn x (wt s)⊙dyn y (wt t) ∈ d) :
    branches l ≤ d := by
  rw [branches,span_le]
  rintro _ ⟨x,y,s,t,p,rfl⟩;exact h _ _ _ _ p

lemma InJ.cyclic (h : InJ l) (n : l.Nodup) (big : 3 ≤ l.length) : Cyclic l := by
  intro v m
  apply separation
  intro g z
  have a : cycles l ≤ LinearMap.ker g := le_trans le_sup_left z
  have k : rel l ≤ LinearMap.ker g := le_trans le_sup_right z
  have j : branches l ≤ LinearMap.ker g := by
    apply branches_le
    intro x y s t q
    rw [LinearMap.mem_ker,←trimmed (words_mul (dyn_words x (word s)) (dyn_words y (word t)))
      (l:=((x::s)++y::t)) g]
    have eq : trim (x::s++y::t) g=trim l g := by
      funext w
      have f : w.Perm ((x::s)++y::t) ↔ w.Perm l :=
        ⟨fun p => p.trans q,fun p => p.trans q.symm⟩
      simp only [trim,f]
    rw [eq]
    by_cases e : s=[]
    · have ne : t≠[] := by
        have len := q.length_eq
        intro p;simp [e,p] at len;omega
      rw [trace_of a];exact trace_pair n a k _ _ _ _ ne
    exact trace_pair n a k _ _ _ _ e
  have b : twists l ≤ LinearMap.ker g := by
    rintro _ ⟨w,m,rfl⟩
    change g (w+rev w)=0
    rw [←trimmed (show w+rev w ∈ words l from add_mem m (rev_mem m)) g]
    exact trace_reverse n (by rintro rfl;simp at big) a k w
  exact (show rel l ⊔ endParts l ≤ LinearMap.ker g from sup_le k (sup_le b j)) (h.parts n (by omega) m)

def actDiff (z : I) : End I :=
  dyn z + ((times (wt [z])).comp rev + after (wt [z]))

omit [DecidableEq I] in
lemma actDiff_eq (z : I) (u : V I) :
    actDiff z u = dyn z u + (wt [z]⊙rev u+u⊙wt [z]) := rfl

lemma InJ.action (h : InJ l) (n : l.Nodup) (big : 2 ≤ l.length)
    (m : u ∈ Q l) (z : I) (off : z ∉ l) :
    op (dyn z u) = op (wt [z]⊙rev u + u⊙wt [z]) := by
  let M := (radical I).comap (actDiff z)
  have eq (a : V I) : a ∈ M ↔ op (dyn z a)=op (wt [z]⊙rev a + a⊙wt [z]) := by
    change actDiff z a ∈ radical I ↔ _
    rw [mem_rad,←op_zero_iff,actDiff_eq,op_add,add_zero_iff]
  have p : rel l ≤ M := by
    intro a ha
    have k := rot_rel (List.nodup_cons.mpr ⟨off,n⟩) List.mem_cons_self (show frame [] [z] a ∈ rel (z::l) by
      have q := frame_rel ha [] [z] (by simp)
      rw [List.nil_append] at q
      rw [←rel_perm (List.perm_append_singleton _ _)]
      exact plus_rel _ (prop_plus _ q))
    rw [rot_post (lacks (rel_words _ ha) off)] at k
    rw [eq,op_rel k,op_add,op_mul,op_mul,op_rel (rev_rel ha),op_rel ha]
    simp
  have b : branches l ≤ M := branches_le fun x y s t _ => (eq _).mpr (branch_action x y z s t)
  have v : twists l ≤ M := by
    rintro _ ⟨w,_,rfl⟩
    exact (eq _).mpr (twist_action z w)
  exact (eq _).mp ((show rel l ⊔ endParts l ≤ M from sup_le p (sup_le v b)) (h.parts n big m))

end
end Br4.LV

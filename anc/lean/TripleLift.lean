import TripleColors
import TracePair

/-! Replacing the final actor z by xzy + xyz + zxy.
The three summands need only exist at the level of words.
No descent of this choice of representatives is assumed. -/
namespace Br4.Plane
open Tone Finset Subgroup
noncomputable section
variable {I : Type} [DecidableEq I] {x y z : I} {l w a : List I}
set_option maxHeartbeats 1100000

def U (l a : List I) (x y z : I) : Vector l :=
  column l (a++[x,z,y]) * column l (a++[x,y,z]) * column l (a++[z,x,y])

omit [DecidableEq I] in
lemma U_orders (q : (a++[z]).Perm l) (x y : I) :
    (a++[x,z,y]).Perm (x::y::l) ∧ (a++[x,y,z]).Perm (x::y::l) ∧
    (a++[z,x,y]).Perm (x::y::l) := by
  have g := insert_pair x y q
  exact ⟨((List.Perm.cons x (List.Perm.swap _ _ [])).append_left a).trans g,g,
    ((List.Perm.swap _ _ _).append_left a).trans
      (((List.Perm.cons x (List.Perm.swap _ _ [])).append_left a).trans g)⟩

lemma U_mem (q : (a++[z]).Perm l) (x y : I) :
    U (x::y::l) a x y z ∈ span (x::y::l) :=
  let g := U_orders q x y
  mul_mem (mul_mem (word_of g.1) (word_of g.2.1)) (word_of g.2.2)

def baseState (P : Probe I) (a : List I) (c : Paint) :=
  (a.map (c ∘ P.label)).foldl bracket (c P.input)

omit [DecidableEq I] in
lemma U_read (d : Panel l) (a : List I) (x y z : I) :
    U l a x y z d = Multiplicative.ofAdd (total d.val.vars (fun c =>
      triple (baseState d.val a c) (c d.val.output) (c (d.val.label x))
        (c (d.val.label y)) (c (d.val.label z)))) := by
  simp only [U,Pi.mul_apply,column,←ofAdd_add,measure,←total_add,triple,baseState,
    List.map_append,List.map_cons,List.map_nil,Function.comp_apply,comb,List.foldl_append]

omit [DecidableEq I] in
theorem U_sym (l a : List I) (x y z : I) : U l a x y z = U l a y x z := by
  funext d
  rw [U_read,U_read]
  apply congrArg Multiplicative.ofAdd
  apply sum_congr rfl
  intro u _
  exact triple_sym _ _ _ _ _

omit [DecidableEq I] in
lemma Fresh.old_tail (h : Fresh x y l) (q : (a++[z]).Perm l) :
    a ⊆ l ∧ z ≠ x ∧ z ≠ y :=
  ⟨fun _ hi => q.mem_iff.mp (by simp [hi]),h.apart _ (List.Subset.refl _) z
    (q.mem_iff.mp (by simp))⟩

theorem Fresh.D_U (h : Fresh x y l) (q : (a++[z]).Perm l) :
    h.D (U (x::y::l) a x y z) = 1 := by
  obtain ⟨m,r,s⟩ := h.old_tail q
  have k : h.tau (U _ a x y z) = U _ a y x z := by
    simp only [U,map_mul,tau_col,List.map_append,h.fix_list m,List.map_cons,List.map_nil,
      Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne r s]
  rw [apply_D,k,←U_sym _ a x y z,vector_two]

lemma Fresh.U_traceAt (h : Fresh x y l) (q : (a++[z]).Perm l) (P : Probe I) (c : Paint) :
    traceAt x y P (a++[x,z,y]) c + traceAt x y P (a++[x,y,z]) c +
      traceAt x y P (a++[z,x,y]) c = comb (c P.input) (c P.output) ((a++[z]).map (c ∘ P.label)) := by
  obtain ⟨m,r,s⟩ := h.old_tail q
  have old (u v : Tone) :
      a.map (insertColors x y (c ∘ P.label) u v) = a.map (c ∘ P.label) := by
    apply List.map_congr_left
    intro i hi
    simp [insertColors,(h.apart a m i hi).1,(h.apart a m i hi).2]
  have left (u v : Tone) : insertColors x y (c ∘ P.label) u v x = u := by simp [insertColors]
  have right (u v : Tone) : insertColors x y (c ∘ P.label) u v y = v := by simp [insertColors,h.diff.symm]
  have last (u v : Tone) : insertColors x y (c ∘ P.label) u v z = c (P.label z) := by
    simp [insertColors,r,s]
  refine Eq.trans ?_ ((triple_trace (baseState P a c) (c P.output) (c (P.label z))).trans ?_)
  · simp only [traceAt,withPair,List.map_append,List.map_cons,List.map_nil,old,left,right,last,
      triple,baseState,comb,List.foldl_append]
    ac_rfl
  · simp only [baseState,comb,List.map_append,List.foldl_append,List.map_cons,List.map_nil,
      Function.comp_apply]

theorem Fresh.trace_U (h : Fresh x y l) (q : (a++[z]).Perm l) :
    h.trace (U _ a x y z) = column _ (a++[z]) := by
  obtain ⟨u,v,w⟩ := U_orders q x y
  rw [U,map_mul,map_mul]
  funext d
  rw [Pi.mul_apply,Pi.mul_apply,h.trace_col u,h.trace_col v,h.trace_col w,←ofAdd_add,←ofAdd_add,
    ←total_add,←total_add]
  apply congrArg Multiplicative.ofAdd
  apply sum_congr rfl
  intro i _
  exact h.U_traceAt q _ _

end
end Br4.Plane

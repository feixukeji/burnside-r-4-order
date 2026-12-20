import ReadingSpace

/-! Changing the starting slot in an evaluation. The identity
is in the homogeneous quotient and works for unequal slot degrees. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {s t l w : List I} {x : I} {v : V I}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 950000

omit [Module F C] in
lemma swap (a b : Slot A) (t : List (Slot A)) :
    value e G a (b::t)=value e G b (a::t) := by
  let g := G.follow e t
  have k : (join e b a).idx=(join e a b).idx := by simp [join,add_comm]
  change (g.run (join e a b).idx (join e a b).val).toAdd =
    (g.run (join e b a).idx (join e b a).val).toAdd
  rw [k]
  exact congrArg Multiplicative.toAdd (g.congr (join e a b).mem (Graded.swap e a.mem b.mem).symm)

omit [Module F C] in
lemma jac (u a b : Slot A) (t : List (Slot A)) :
    value e G u (join e a b::t) =
    value e G u (a::b::t)+value e G u (b::a::t) :=
  congrArg Multiplicative.toAdd (Forms.jac e G u a b t)

lemma first_mul (u : Slot A) (f : I → Slot A) (x : I) (v : V I) :
    read e G u f (wt [x]⊙v)=read e G (join e u (f x)) f v := by
  rw [wt_mul,read_frame];rfl

lemma read_dyn (u : Slot A) (f : I → Slot A) (x : I) (s t : List I) :
    read e G u f (dyn x (wt s)⊙wt t) =
      value e G u (applyList e (f x) (s.map f)::t.map f) := by
  induction s using List.reverseRecOn generalizing u t with
  | nil => rw [dyn,ad_wt,act_nil,wt_wt,read_wt];rfl
  | append_singleton s i ih =>
    have k : dyn x (wt (s++[i]))=lie (dyn x (wt s)) (wt [i]) := by
      rw [dyn,ad_wt,act_last,ad_wt]
    rw [k,lie,LV.add_mul,map_add,LV.mul_assoc,LV.mul_assoc (wt [i]),wt_wt,
      first_mul,ih,ih,List.map_append,List.map_singleton,List.map_append,List.map_singleton]
    have z : applyList e (f x) (s.map f ++ [f i])=join e (applyList e (f x) (s.map f)) (f i) := by
      simp [applyList,List.foldl_append]
    rw [z,jac];rfl

variable [DecidableEq I]

def assign (f : I → Slot A) (x : I) (u : Slot A) (i : I) :=
  if i=x then u else f i
@[simp] lemma assign_self (f : I → Slot A) (x : I) (u : Slot A) : assign f x u x=u := by
  simp [assign]
lemma assign_off (f : I → Slot A) (x : I) (u : Slot A) (m : x ∉ l) :
    l.map (assign f x u)=l.map f := by
  apply List.map_congr_left
  intro i hi
  simp [assign,show i≠x from fun z => m (z ▸ hi)]

theorem reroot (f : I → Slot A) (u : Slot A) (nd : l.Nodup) (m : x∈l) (g : v ∈ words l) :
    read e G u f v = read e G (f x) (assign f x u) (rot x v) := by
  refine eq_on (g:=(read e G (f x) (assign f x u)).comp (rot x)) g ?_
  intro w q
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr m)
  obtain ⟨a,b⟩ := lone (q.nodup_iff.mpr nd)
  rw [LinearMap.comp_apply,rot_at a b,read_dyn,assign_self,
    assign_off _ _ _ a,assign_off _ _ _ b,read_wt,List.map_append,List.map_cons,appendValue,swap]

end
end Br4.Fold

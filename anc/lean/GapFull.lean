import GapInsertion
import DifferenceFormula

/-! Insertion at the last label of a full norm is zero modulo J.
The proof projects back to full support only after the norm argument. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y z : I} {l w : List I} {u : V I}
set_option maxHeartbeats 1000000

def floorJ (x y : I) (l : List I) := rel l ⊔ J x y l

structure TwoNew (x y : I) (l : List I) : Prop where
  clean : (x::y::l).Nodup

omit [DecidableEq I] in
lemma TwoNew.pair (h : TwoNew x y l) : Pair x y (x::y::l) :=
  ⟨h.clean,List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,
    fun e => (List.nodup_cons.mp h.clean).1 (by simp [e])⟩

omit [DecidableEq I] in
lemma TwoNew.nd (h : TwoNew x y l) : l.Nodup :=
  (List.nodup_cons.mp (List.nodup_cons.mp h.clean).2).2

omit [DecidableEq I] in
lemma TwoNew.apart (h : TwoNew x y l) : Block.Apart x y l :=
  (pair_apart (a:=[]) h.clean).2

omit [DecidableEq I] in
lemma TwoNew.order (h : TwoNew x y l) (q : w.Perm l) : TwoNew x y w :=
  ⟨((q.cons y).cons x).nodup_iff.mpr h.clean⟩

variable {g : Test I}
lemma TwoNew.policy (h : TwoNew x y l) (k : floorJ x y (x::y::l) ≤ LinearMap.ker g) :
    Patch.Policy x y true (reader h.clean (le_trans le_sup_left k)) :=
  Patch.install h.pair (le_trans le_sup_left k) (le_trans (le_trans le_sup_left le_sup_right) k)
    (fun _ => le_trans (le_trans le_sup_right le_sup_right) k)

lemma TwoNew.norm (h : TwoNew x y l) (k : floorJ x y (x::y::l) ≤ LinearMap.ker g)
    (q : (w++[z]).Perm l) : g (sep x y z (cubic (w++[z]))) = 0 := by
  have a := h.order q
  have off : z ∉ w := (List.nodup_cons.mp ((List.perm_append_singleton z w).nodup_iff.mp a.nd)).1
  have d := a.apart z (by simp)
  have norm := (h.policy k).insert_norm d.1 d.2 (w:=w)
    (fun i m => a.apart _ (List.mem_append_left _ m))
  let v := inc (w++[z])
  have e : sep x y z (power v) = power (inc w+(Patch.hole x y z + inc w⊙Patch.hole x y z)) := by
    have z1 : sep x y z (wt [z]) = Patch.hole x y z := by rw [sep_wt];simp [around,Patch.hole]
    have z2 : sep x y z v = inc w + (Patch.hole x y z + inc w ⊙ Patch.hole x y z) := by
      rw [show v=inc (w++[z]) from rfl,inc_app,inc_one,map_add,map_add,sep_inc x y off,z1]
      rw [show sep x y z (inc w⊙wt [z]) = sep x y z (inc w) ⊙ sep x y z (wt [z])
        from sub_mul _ _ _,sep_inc _ _ off,z1,_root_.add_assoc]
    unfold power
    rw [←z2,sep,sub_mul,sub_mul]
  rw [←e,eval_select,sep_select h.clean (q.mem_iff.mp (by simp : z ∈ w++[z])),
    ←select_perm q] at norm
  unfold v power at norm
  rwa [select_cube] at norm

end
end Br4.LV

import MergeBoth

/-! Products of independent pair differences and removal of a split before detection. -/
namespace Br4.LV
open Submodule Triples
noncomputable section
variable {I : Type} [DecidableEq I] {l w s t : List I} {x y z : I} {v : V I}
set_option maxHeartbeats 1100000

def differences : List (I × I) → End I
  | [] => LinearMap.id
  | (x,y)::p => (differences p).comp (diff x y)
lemma differences_cons (x y : I) (p : List (I×I)) (v : V I) :
    differences ((x,y)::p) v=differences p (diff x y v) := rfl
lemma differences_nil (v : V I) : differences [] v=v := rfl

variable {p : List (I×I)}

lemma differences_apply {U : Submodule F (V I)} (m : v ∈ U)
    (h : ∀ a b, (a,b)∈p → ∀ w∈U, diff a b w ∈ U) : differences p v ∈ U := by
  induction p generalizing v with
  | nil => exact m
  | cons i p ih =>
    rcases i with ⟨a,b⟩
    exact ih (h _ _ List.mem_cons_self _ m) (fun _ _ t => h _ _ (List.mem_cons_of_mem _ t))

lemma differences_Q (m : v ∈ Q l) (h : ∀ a b, (a,b)∈p → Pair a b l) :
    differences p v ∈ Q l := differences_apply m fun a b e _ k => (h a b e).diff_Q k
lemma differences_words (m : v ∈ words l) (h : ∀ a b, (a,b)∈p → Pair a b l) :
    differences p v ∈ words l := differences_apply m fun a b e _ k => (h a b e).diff_mem k

lemma differences_comm (h : ∀ a b, (a,b)∈p → Remote x y a b) (T : End I)
    (c : ∀ a b, Remote x y a b → ∀ w, diff a b (T w)=T (diff a b w)) (v : V I) :
    differences p (T v)=T (differences p v) := by
  induction p generalizing v with
  | nil => rfl
  | cons i p ih =>
    rcases i with ⟨a,b⟩
    rw [differences_cons,c a b (h _ _ List.mem_cons_self),differences_cons]
    exact ih (fun _ _ t => h _ _ (List.mem_cons_of_mem _ t)) _

omit [DecidableEq I] in
lemma pack_before (p : List (I×I)) (x : I) (l : List I) :
    (x::pack p l).Perm (pack p (x::l)) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    rcases i with ⟨a,b⟩
    rw [pack,pack]
    exact (List.perm_middle (l₁:=[a,b])).symm.trans ((ih.cons b).cons a)

omit [DecidableEq I] in
lemma TwoNew.remote_pair {a b : I} (h : TwoNew x y l) (p : Pair a b l) : Remote x y a b :=
  ⟨(h.apart _ p.left).1.symm,(h.apart _ p.right).1.symm,(h.apart _ p.left).2.symm,
    (h.apart _ p.right).2.symm⟩

lemma cancel_first (h : TwoNew x y l) (d : ∀ a b, (a,b)∈p → Pair a b l)
    {u w : V I} (m : w ∈ words (x::l)) (e : u+phi x y w ∈ Q (y::x::l))
    (k : differences p u ∈ Q (y::x::l)) : differences p w ∈ Q (x::l) := by
  have z := differences_Q (p:=p) e (fun i j b =>
    ⟨h.insert.pair.nd,by simp [(d i j b).left],by simp [(d i j b).right],(d _ _ b).ne⟩)
  have t := differences_words (p:=p) m (fun i j b =>
    ⟨h.insert.nd,by simp [(d i j b).left],by simp [(d i j b).right],(d _ _ b).ne⟩)
  have r (a b) (m : (a,b)∈p) := h.remote_pair (d _ _ m)
  rw [map_add,differences_comm r (phi x y) (fun _ _ g => g.split)] at z
  exact h.insert.detect t ((Submodule.add_mem_iff_right _ k).mp z)

end
end Br4.LV

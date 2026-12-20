import AllDiagonal

/-! Three coset representatives of the pair subgroup. Their difference is full symmetrization. -/
namespace Br4.LV
open Submodule Triples
noncomputable section
variable {I : Type} [DecidableEq I] {l w s t : List I} {x y z : I} {v : V I}
set_option maxHeartbeats 1100000

structure Third (x y z : I) (l : List I) : Prop where
  ins : Insertion x y l
  both : Pair x z l

omit [DecidableEq I] in
lemma Third.zne (h : Third x y z l) : z ≠ y :=
  fun r => h.ins.fresh (r ▸ h.both.right)
omit [DecidableEq I] in
lemma Third.tri (h : Third x y z l) : Triangle x y z (y::l) :=
  ⟨h.ins.pair,⟨h.ins.pair.nd,List.mem_cons_self,List.mem_cons_of_mem _ h.both.right,
    h.zne.symm⟩,h.both.ne⟩
omit [DecidableEq I] in
lemma TriplesSide (t : Triangle x y z l) : Pair x z l := ⟨t.first.nd,t.first.left,t.last.right,t.side⟩

def fan (x y z : I) : End I := LinearMap.id + tau y z + tau x z
def sym (x y z : I) := (diff x y).comp (fan x y z)
def triEnd (x y z : I) := ends x y + ends x z + ends y z

lemma fan_eq (x y z : I) (v : V I) : fan x y z v = v + tau y z v + tau x z v := rfl
lemma triEnd_eq (x y z : I) (v : V I) : triEnd x y z v=ends x y v+ends x z v+ends y z v := rfl
lemma fan_mem (h : Triangle x y z l) (m : v ∈ words l) : fan x y z v ∈ words l := by
  rw [fan_eq];exact add_mem (add_mem m (h.last.tau_mem m)) ((TriplesSide h).tau_mem m)
lemma fan_Q (h : Triangle x y z l) (m : v ∈ Q l) : fan x y z v ∈ Q l := by
  rw [fan_eq];exact add_mem (add_mem m (h.last.tau_Q m)) ((TriplesSide h).tau_Q m)
lemma triple_move (ne : z≠x) (nf : z≠y) (v : V I) :
    tau x y (tau y z v) = tau x z (tau x y v) := by
  rw [tau_comm y z,tau_comm x z,←tau_three nf ne,tau_comm y x,tau_sq]

lemma sym_def (h : Triangle x y z l) (v : V I) : sym x y z v=fan x y z (diff x y v) := by
  have a := triple_move h.side.symm h.last.ne.symm v
  have b := triple_move h.last.ne.symm h.side.symm v
  rw [tau_comm y x] at b
  simp only [sym,LinearMap.comp_apply,diff_eq,fan_eq,map_add,a,b]
  ac_rfl

lemma sym_zero (h : Triangle x y z l) (v : V I) : sym x y z (diff x y v)=0 := by
  rw [sym_def h,diff_sq,map_zero]

lemma sym_last (h : Triangle x y z l) (v : V I) : sym x y z (diff y z v)=0 := by
  have a := triple_move h.first.ne.symm h.last.ne v
  rw [tau_comm z y] at a
  have b : fan x y z (diff y z v) = diff x y (tau x z v) := by
    rw [fan_eq,diff_eq y z,map_add,tau_sq,add_comm (tau y z v),LV.two,zero_add,map_add,a,diff_eq]
  rw [sym,LinearMap.comp_apply,b,diff_sq]

lemma Insertion.j_mem (h : Insertion x y l) (m : v ∈ words l) :
    j x y v ∈ words (y::l) :=
  h.pair.J_sub (mem_sup_right (h.j_adj m))
end
end Br4.LV

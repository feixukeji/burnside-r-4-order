import RemoteFront

/-! Passing a fresh pair through the older triple operator, modulo J of the fresh pair. No additional unpaired actor is needed. -/
namespace Br4.LV
open Submodule Triples
noncomputable section
variable {I : Type} [DecidableEq I] {l w s t : List I} {x y z : I} {v : V I}
set_option maxHeartbeats 1100000

variable {a b c : I}
omit [DecidableEq I] in
lemma TwoNew.drop (h : TwoNew x y (b::l)) : TwoNew x y l := by
  have e := (List.perm_middle (l₁:=[x,y]) (a:=b) (l₂:=l)).nodup_iff.mp h.clean
  exact ⟨(List.nodup_cons.mp e).2⟩

theorem TwoNew.through (h : TwoNew x y (b::l)) (t : Third a b c l) (m : v∈words l) :
    complete a b c (front x y v) + front x y (complete a b c v) ∈ floorJ x y (x::y::b::l) := by
  have r := h.remote_pair t.ins.pair
  have d := h.drop.remote_pair t.both
  have w : Remote x y b c := ⟨r.xb,d.xb,r.yb,d.yb⟩
  have z := h.longer t
  have q : (b::x::y::l).Perm (x::y::b::l) := (List.perm_middle (l₁:=[x,y])).symm
  have b₀ := r.split_J h.drop.pair z.ins (h.drop.move_mod t.both.right m)
  rw [floorJ_perm _ _ q,map_add,r.sep_phi t.both.ne.symm t.zne,
    add_comm] at b₀
  have b₁ := h.move_mod (List.mem_cons_of_mem b t.both.right) (t.ins.phi_words m)
  have b₂ := Submodule.add_mem _ b₀ b₁
  rw [bridge] at b₂
  rw [z.split_all,t.split_all,←fan_front d w,←map_add]
  have tr : Triangle a b c (x::y::b::l) :=
    ⟨z.tri.first.order q.symm,z.tri.last.order q.symm,t.tri.side⟩
  exact fan_J tr d w b₂

lemma differences_fan (r : Remote x y a b) (d : Remote x y a c) (v : V I) :
    diff x y (fan a b c v)=fan a b c (diff x y v) := by
  have t : Remote x y b c := ⟨r.xb,d.xb,r.yb,d.yb⟩
  simp only [fan_eq,diff_eq,map_add,tau_far t,tau_far d]
  ac_rfl

theorem differences_complete {p : List (I×I)}
    (h : ∀ x y, (x,y)∈p → Remote x y a b ∧ Remote x y a c)
    (v : V I) : differences p (complete a b c v)=complete a b c (differences p v) := by
  induction p generalizing v with
  | nil => rfl
  | cons i p ih =>
    rcases i with ⟨x,y⟩
    obtain ⟨r,d⟩ := h _ _ List.mem_cons_self
    have e : diff x y (complete a b c v)=complete a b c (diff x y v) := by
      rw [complete,LinearMap.comp_apply,LinearMap.comp_apply,sym,LinearMap.comp_apply,
        LinearMap.comp_apply,r.transpose.swap,differences_fan r d,r.transpose.join]
    rw [differences_cons,e,differences_cons]
    exact ih (fun _ _ k => h _ _ (List.mem_cons_of_mem _ k)) _

end
end Br4.LV

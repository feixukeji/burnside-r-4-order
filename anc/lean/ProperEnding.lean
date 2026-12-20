import ScalarSeparation

/-! The full cubic modulo proper relations is represented by the
component containing its final two letters. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y z t : I} {l w : List I} {u v : V I}
set_option maxHeartbeats 1100000

omit [DecidableEq I] in
lemma repeated_deriv (h : u ∈ marked z) (v : V I) : deriv u v ∈ part (repeats z) := by
  exact add_mem (add_mem (part_repeat_mul (repeat_two h h) v).1
    (repeat_two (mul_has_left h v) h)) (repeat_two (mul_has_right h v) h)

omit [DecidableEq I] in
lemma repeated_power (h : u ∈ marked z) : power u ∈ part (repeats z) :=
  (part_repeat_mul (repeat_two h h) u).1

omit [DecidableEq I] in
lemma avoid_deriv (h : u ∈ avoid z) (g : v ∈ avoid z) : deriv u v ∈ avoid z :=
  add_mem (add_mem (avoid_mul (avoid_mul h h) g) (avoid_mul (avoid_mul h g) h))
    (avoid_mul (avoid_mul g h) h)

omit [DecidableEq I] in
lemma increment_seen (u : V I) (z : I) : wt [z] + u⊙wt [z] ∈ marked z :=
  add_mem (part_atom (p:=fun l => z∈l) List.mem_cons_self)
    (mul_has_right (has (word [z]) List.mem_cons_self) _)

lemma proper_nonconstant (nd : l.Nodup) (s : List I) (k : op u=0) :
    select l (inc s⊙u) ∈ proper l := by
  have m : inc s ∈ part (fun w => w≠[]) := part_total fun _ h => Cubic.nonempty_sub h
  refine part_ind (d:=fun v => select l (v⊙u) ∈ proper l) m (by simp) ?_ ?_
  · intro w g;rw [wt_mul];exact select_frame_proper nd k (.inl g)
  · intro _ _ p q;rw [add_mul,map_add];exact add_mem p q

lemma cubic_last (nd : (w++[z]).Nodup) :
    cubic (w++[z])+select (w++[z]) (deriv (inc w) (wt [z])) ∈ proper (w++[z]) := by
  have off := (List.nodup_cons.mp ((List.perm_append_singleton z w).nodup_iff.mp nd)).1
  have d := deriv_legal w (single_inc z) (has (word [z]) List.mem_cons_self)
  have a := proper_nonconstant nd w d
  rw [←select_cube,←power,power_app,map_add,map_add,map_add,
    omit_mark (by simp : z∈w++[z]) (avoid_power off),
    omit_repeat nd (repeated_power (increment_seen _ _)),
    omit_repeat nd (repeated_deriv (increment_seen _ _) _),zero_add,zero_add,add_zero,
    map_add,add_right_comm,two,zero_add]
  exact a

def finalPart (w : List I) (t : I) (p : V I) :=
  LV.symm (inc w) (wt [t]+inc w⊙wt [t]) p

theorem cubic_final (nd : (w++[t,z]).Nodup) :
    cubic (w++[t,z]) + select (w++[t,z]) (finalPart w t (wt [z])) ∈ proper (w++[t,z]) := by
  have g := cubic_last (w:=w++[t]) (z:=z) (by simpa using nd)
  have off : t ∉ w := fun h => (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
  have nz : t≠z := by simpa using (List.nodup_append.mp nd).2.1
  rw [List.append_assoc,List.singleton_append,inc_app,inc_one,
    _root_.add_assoc (inc w),deriv_add,map_add,map_add,
    omit_mark (by simp : t∈w++[t,z]) (avoid_deriv (avoid_inc off) (avoid_letter nz)),
    omit_repeat nd (repeated_deriv (increment_seen _ _) _),zero_add,zero_add] at g
  exact g

end
end Br4.LV

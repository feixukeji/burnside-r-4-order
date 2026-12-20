import OrderCuts

/-! If four actor positions lie in the plane, a contributing path
configuration has a single cut in the interior. We count the
non-axis positions by a recursive degree. -/
namespace Br4.Compare
open LV Plane
open Plane.Tone (axis zero)
variable {I : Type} {w : Plane.W}
set_option maxHeartbeats 900000

def weight (u : Tone) := if u=axis then 0 else 1
def degree (w : Plane.W) : ℕ := (w.map weight).sum
@[simp] lemma degree_cons (u : Tone) (w : Plane.W) :
    degree (u::w)=weight u+degree w := rfl

def project (a : Tone) := bracket axis a
def edgeValue (a d : Tone) (i : Tone × Tone) := dot (project a) i.1 * dot (project d) i.2
def edgeSum (a d : Tone) (w : Plane.W) := ((edges w).map (edgeValue a d)).sum

lemma edge_step (a b c d : Tone) (l : Plane.W) :
    edgeSum a d (b::c::l) = edgeValue a d (b,c) + edgeSum a d (c::l) := rfl

lemma middle_axis (a d : Tone) (w : Plane.W) : edgeSum a d (axis::w)=edgeSum a d w := by
  cases w with
  | nil => rfl
  | cons c w =>
    have z : dot (project a) axis=0 := by cases a <;> rfl
    rw [edge_step,edgeValue,z,MulZeroClass.zero_mul,zero_add]

lemma edge_zero_left (d : Tone) (w : Plane.W) : edgeSum axis d w=0 :=
  List.sum_eq_zero fun _ h => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rw [edgeValue,show dot (project axis) i.1=0 by rfl,MulZeroClass.zero_mul]

lemma edge_zero_right (a : Tone) (w : Plane.W) : edgeSum a axis w=0 :=
  List.sum_eq_zero fun _ h => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rw [edgeValue,show dot (project axis) i.2=0 by rfl,MulZeroClass.mul_zero]

lemma edge_small (a d : Tone) (h : degree w < 2) : edgeSum a d w=0 := by
  induction w using edges.induct with
  | case1 | case2 => rfl
  | case3 b c l ih =>
    rw [degree_cons] at h
    by_cases e : b=axis
    · subst b;rw [middle_axis,ih (by omega)]
    have k : c=axis := by
      by_contra n
      rw [degree_cons,weight,if_neg e,weight,if_neg n] at h;omega
    have z : dot (project d) c=0 := by subst c;cases d <;> rfl
    rw [edge_step,edgeValue,z,MulZeroClass.mul_zero,zero_add,ih (by omega)]

lemma squeeze_axis (a : Tone) : bracket (project a) axis=project a := by cases a <;> rfl

lemma empty_walk (a d : Tone) (h : degree w=0) :
    comb (project a) d w = dot (project a) d := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [degree_cons] at h
    have e : i=axis := by by_contra n;rw [weight,if_neg n] at h;omega
    subst i;rw [comb,List.foldl_cons,squeeze_axis]
    exact ih (by omega)

lemma two_walk (a d : Tone) (h : degree w=2) :
    comb (project a) (project d) w = edgeSum a d w := by
  induction w using edges.induct with
  | case1 => contradiction
  | case2 x => simp [degree,weight] at h;split at h <;> contradiction
  | case3 b c l ih =>
    rw [degree_cons] at h
    by_cases e : b=axis
    · subst b
      rw [middle_axis,comb,List.foldl_cons,squeeze_axis]
      exact ih (by simpa [weight] using h)
    rw [weight,if_neg e] at h
    rw [edge_step,edge_small _ _ (by omega : degree (c::l)<2),add_zero]
    by_cases k : c=axis
    · subst c
      have v : bracket (bracket (project a) b) axis=zero := by
        cases b <;> cases a <;> first | rfl | contradiction
      rw [comb,List.foldl_cons,List.foldl_cons,v,edgeValue,
        show dot (project d) axis=0 by cases d <;> rfl,MulZeroClass.mul_zero]
      exact comb_zero zero _ _
    rw [degree_cons,weight,if_neg k] at h
    have g : degree l=0 := by omega
    have r : project (bracket (bracket (project a) b) c) = bracket (bracket (project a) b) c := by
      cases b <;> cases c <;> cases a <;> first | rfl | contradiction
    rw [comb,List.foldl_cons,List.foldl_cons,←r]
    refine (empty_walk _ _ g).trans ?_
    rw [r]
    cases a <;> cases b <;> cases c <;> cases d <;> first | contradiction | decide

lemma four_actors (a d : Tone) (w : Plane.W) (h : degree (a::w++[d])=4) :
    comb axis axis (a::w++[d]) = edgeSum a d w := by
  rw [comb_append]
  change comb (project a) (project d) w = _
  by_cases i : a=axis
  · subst a;rw [edge_zero_left];exact comb_zero zero _ _
  by_cases j : d=axis
  · subst d;rw [edge_zero_right,comb];generalize _root_.List.foldl _ _ _ = z;cases z <;> rfl
  have len : degree (a::w++[d]) = weight a + degree w + weight d := by
    simp [degree,add_assoc]
  rw [len,weight,if_neg i,weight,if_neg j] at h
  exact two_walk a d (by omega)

end Br4.Compare

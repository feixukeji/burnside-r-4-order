import PlaneData
import Mathlib.Tactic.Abel

/-! Local relations for three-column sums. Exchanging adjacent
positions produces a bracket in a single position, since the terms
in different columns occur in cancelling pairs. -/
namespace Br4.Plane
open Tone Scalar
set_option maxHeartbeats 850000
variable {x y : Tone}

lemma transpose (x y z : Tone) : dot (bracket x y) z = dot x (bracket y z) := by
  cases x <;> cases y <;> cases z <;> rfl

lemma comm (x y : Tone) : bracket x y = bracket y x := by cases x <;> cases y <;> rfl

lemma comb_append (x y z : Tone) (w : W) :
    comb x y (w++[z]) = comb x (bracket y z) w := by
  simp only [comb,List.foldl_append,List.foldl_cons,List.foldl_nil,transpose]
  rw [comm z y]

lemma comb_v (x y : Tone) (w : W) : comb x y (axis::axis::w)=comb x y (axis::w) := by
  have h : bracket (bracket x axis) axis = bracket x axis := by cases x <;> rfl
  simp only [comb,List.foldl_cons,h]

lemma comb_zero (x y : Tone) (w : W) : comb x y (zero::w) = 0 := by
  have h (s : W) : s.foldl bracket zero = zero := by
    induction s with
    | nil => rfl
    | cons a s ih => rw [List.foldl_cons,bracket];exact ih
  rw [comb,List.foldl_cons,comm x zero,bracket,h];rfl

lemma comb_pair (x y a b : Tone) (w : W) :
    comb x y (a::b::w)+comb x y (b::a::w) = comb x y (bracket a b::w) := by
  induction w using List.reverseRecOn generalizing y with
  | nil => cases x <;> cases y <;> cases a <;> cases b <;> decide
  | append_singleton w c ih =>
    rw [←List.cons_append,←List.cons_append,←List.cons_append,←List.cons_append,
        ←List.cons_append,comb_append,comb_append,comb_append,ih]

structure Local (f : W → F) : Prop where
  flip : ∀ a b w, f (a::b::w)+f (b::a::w) = f (bracket a b::w)
  idem : ∀ w, f (axis::axis::w) = f (axis::w)
  dead : ∀ w, f (zero::w) = 0

lemma Local.add {f g : W → F} (h : Local f) (k : Local g) :
    Local (fun l => f l + g l) := by
  refine ⟨fun a b w => ?_,fun w => ?_,fun w => ?_⟩
  · rw [add_add_add_comm,h.flip,k.flip]
  · rw [h.idem,k.idem]
  · rw [h.dead,k.dead,add_zero]

lemma local_comb (x y : Tone) (a b : W) : Local (fun w => comb x y (a++w++b)) := by
  let u := a.foldl bracket x
  have eq : (fun w => comb x y (a++w++b)) = (fun w => comb u y (w++b)) := by
    funext w;simp [comb,u,List.foldl_append]
  rw [eq]
  exact ⟨fun _ _ _ => comb_pair _ _ _ _ _,fun _ => comb_v _ _ _,fun _ => comb_zero _ _ _⟩

structure Columns (f : Scalar.Test Tone) : Prop where
  one : ∀ l b c : W, Local (fun w => f (l++w) b c)
  two : ∀ a l c : W, Local (fun w => f a (l++w) c)
  three : ∀ a b l : W, Local (fun w => f a b (l++w))

lemma constant : Local (fun _ => (0:F)) := ⟨by simp,by simp,by simp⟩

lemma start (x y : Tone) : Columns (onto (comb x y)) := by
  constructor
  · intro l b c
    by_cases h : (b.isEmpty || c.isEmpty)=true
    · constructor <;> intros <;> simp [onto,h,Bool.or_assoc]
    have g := local_comb x y l (b++c)
    simp only [Bool.or_eq_true,not_or] at h
    constructor
    · intro a d w
      simpa [onto,h.1,h.2] using g.flip a d w
    · intro w;simpa [onto,h.1,h.2] using g.idem w
    · intro w;simpa [onto,h.1,h.2] using g.dead w
  · intro a l c
    have g := local_comb x y (a++l) c
    by_cases h : (a.isEmpty || c.isEmpty)=true
    · rcases Bool.or_eq_true_iff.mp h with h|h <;> constructor <;> intros <;> simp [onto,h]
    simp only [Bool.or_eq_true,not_or] at h
    constructor
    · intro b d w;simpa [onto,h.1,h.2] using g.flip b d w
    · intro w;simpa [onto,h.1,h.2] using g.idem w
    · intro w;simpa [onto,h.1,h.2] using g.dead w
  · intro a b l
    have g := local_comb x y (a++b++l) []
    by_cases h : (a.isEmpty || b.isEmpty)=true
    · rcases Bool.or_eq_true_iff.mp h with h|h <;> constructor <;> intros <;> simp [onto,h]
    simp only [Bool.or_eq_true,not_or] at h
    constructor
    · intro d e w;simpa [onto,h.1,h.2] using g.flip d e w
    · intro w;simpa [onto,h.1,h.2] using g.idem w
    · intro w;simpa [onto,h.1,h.2] using g.dead w

lemma Columns.push {f : Scalar.Test Tone} (h : Columns f) (x : Tone) : Columns (branch x f) := by
  constructor
  · intro l b c
    exact ((h.one (x::l) b c).add (h.one l (x::b) c)).add (h.one l b (x::c))
  · intro a l c
    exact ((h.two (x::a) l c).add (h.two a (x::l) c)).add (h.two a l (x::c))
  · intro a b l
    exact ((h.three (x::a) b l).add (h.three a (x::b) l)).add (h.three a b (x::l))
end Br4.Plane

import FamilyTriples

/-! Consecutive reductions on lists of repeated letters. The last double remains available for the end adjustment. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

variable {L : List (Slot A)}

lemma free_three (a : A) (h : 2≤L.length) :
    family e G (letter a::letter a::letter a::L) ≤ family e G (square a::letter a::L) := by
  cases L with
  | nil => contradiction
  | cons u L =>
    erw [family_perm e G (List.perm_middle (l₁:=[letter a,letter a,letter a]) (a:=u) (l₂:=L)),
      family_perm e G (List.perm_middle (l₁:=[square a,letter a]) (a:=u) (l₂:=L))]
    exact triples_merge e G a u (by simpa using h)

lemma free_two (a b : A) (h : 2≤L.length) :
    family e G (letter a::letter a::letter b::letter b::L) ≤ family e G (square a::letter b::letter b::L) := by
  cases L with
  | nil => contradiction
  | cons u L =>
    erw [family_perm e G (List.perm_middle (l₁:=[letter a,letter a,letter b,letter b]) (a:=u) (l₂:=L)),
      family_perm e G (List.perm_middle (l₁:=[square a,letter b,letter b]) (a:=u) (l₂:=L))]
    exact doubles_merge e G a b u (by simpa using h)

def double (D : List A) := D.flatMap fun x => [letter x,letter x]
def triple (K : List A) := K.flatMap fun x => [letter x,letter x,letter x]

lemma double_cons (x : A) (D : List A) :
    double (x::D) = letter x::letter x::double D := rfl
lemma triple_cons (x : A) (K : List A) :
    triple (x::K) = letter x::letter x::letter x::triple K := rfl
lemma double_len (D : List A) : (double D).length = 2*D.length := by
  induction D with
  | nil => rfl
  | cons x D ih => rw [double_cons,List.length_cons,List.length_cons,ih,List.length_cons];omega
lemma triple_len (K : List A) : (triple K).length = 3*K.length := by
  induction K with
  | nil => rfl
  | cons x K ih => rw [triple_cons,List.length_cons,List.length_cons,List.length_cons,ih,List.length_cons];omega

theorem fold_two (a : A) (D : List A) (h : 2≤L.length+D.length-1) :
    family e G (double D++letter a::letter a::L) ≤
      family e G (letter a::letter a::(D.map square++L)) := by
  induction D generalizing L with
  | nil => exact le_rfl
  | cons x D ih =>
    have b := List.length_cons (a:=x) (as:=D)
    rw [double_cons,List.cons_append,List.cons_append,
      family_perm e G ((Plane.insert_pair _ _ (List.Perm.refl (double D++L))).cons _ |>.cons _)]
    refine (free_two e G x a (by rw [List.length_append,double_len];omega)).trans ?_
    have o : (square x::letter a::letter a::(double D++L)).Perm
        (double D++letter a::letter a::square x::L) := by
      refine ((List.perm_middle (l₁:=[letter a,letter a]) (a:=square x) (l₂:=double D++L)).symm).trans ?_
      exact (((List.perm_middle (l₁:=double D) (l₂:=L) (a:=square x)).symm.cons _ |>.cons _).trans (Plane.insert_pair _ _ (List.Perm.refl (double D++square x::L))).symm)
    rw [family_perm e G o]
    refine (ih (L:=square x::L) (by simp;omega)).trans ?_
    exact (family_perm e G (List.perm_middle.cons _ |>.cons _)).le

end
end Br4.Fold

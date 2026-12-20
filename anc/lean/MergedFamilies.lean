import MultipleMerge

/-! Upper bounds in the quotient, first for raw lists with given numbers of triple, double and single letters. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

open Module
variable {L : List (Slot A)}

theorem fold_three (K : List A) (h : 4≤L.length+2*K.length) :
    family e G (triple K++L) ≤ family e G (twins K++L) := by
  induction K generalizing L with
  | nil => exact le_rfl
  | cons a K ih =>
    rw [List.length_cons] at h
    rw [triple_cons,List.cons_append,List.cons_append,List.cons_append]
    refine (free_three e G a (by rw [List.length_append,triple_len];omega)).trans ?_
    have o := (Plane.insert_pair (square a) (letter a) (List.Perm.refl (triple K++L))).symm
    rw [family_perm e G o]
    refine (ih (L:=square a::letter a::L) (by simp;omega)).trans ?_
    exact (family_perm e G (Plane.insert_pair _ _ (List.Perm.refl (twins K++L)))).le

theorem fold_all (K D : List A) (h : 5≤L.length+D.length+K.length) (n : K≠[]) :
    family e G (double D++(triple K++L)) ≤ family e G (twins K++(D.map square++L)) := by
  refine le_trans ?_ (fold_three e G K (L:=D.map square++L)
    (by rw [List.length_append,List.length_map];omega))
  cases K with
  | nil => contradiction
  | cons x K =>
    rw [List.length_cons] at h
    rw [triple_cons,List.cons_append,List.cons_append,List.cons_append]
    refine (fold_two e G x D (by rw [List.length_cons,List.length_append,triple_len];omega)).trans ?_
    have p : (D.map square++letter x::(triple K++L)).Perm
        (letter x::(triple K++(D.map square++L))) := by
      refine List.perm_middle.trans ?_
      rw [←List.append_assoc,←List.append_assoc]
      exact (List.perm_append_comm.append_right _).cons _
    exact (family_perm e G (p.cons _ |>.cons _)).le

def rawSlots (K D R : List A) := double D++(triple K++R.map letter)

theorem fold_no_triples (a : A) (D R : List A) (h : 4≤D.length+R.length) :
    family e G (rawSlots [] (a::D) R) ≤
      family e G (letter a::letter a::(D.map square++R.map letter)) := by
  change family e G (letter a::letter a::(double D++R.map letter)) ≤ _
  rw [family_perm e G (Plane.insert_pair _ _ (List.Perm.refl (double D++R.map letter))).symm]
  exact fold_two e G _ _ (by rw [List.length_map];omega)

variable [Module.Finite F C]

theorem no_triples_bound (a : A) (D R : List A) (h : 4≤D.length+R.length) :
    finrank F ↥(family e G (rawSlots [] (a::D) R)) ≤ b (D.length+R.length+1)+1 := by
  refine (Submodule.finrank_mono (fold_no_triples e G a D R h)).trans ?_
  have z : (D.map square++R.map letter).length=D.length+R.length := by simp
  generalize D.map square++R.map letter = L at z ⊢
  cases L with
  | nil => simp at z;omega
  | cons u L =>
    rw [List.length_cons] at z
    erw [family_perm e G (List.perm_middle (l₁:=[letter a,letter a]) (a:=u) (l₂:=L)),←z]
    exact last_pair e G _ _ (L:=L) (by omega)

theorem any_triples_bound (K D R : List A) (h : 5≤D.length+R.length+K.length)
    (ne : K≠[]) (m : 1≤D.length+R.length) :
    finrank F ↥(family e G (rawSlots K D R)) ≤ capacity (D.length+R.length) := by
  refine (Submodule.finrank_mono (fold_all e G K D (L:=R.map letter)
    (by rw [List.length_map];omega) ne)).trans ?_
  have z : (D.map square++R.map letter).length=D.length+R.length := by simp
  generalize D.map square++R.map letter = L at z ⊢
  cases L with
  | nil => simp at z;omega
  | cons u L =>
    rw [List.length_cons] at z
    rw [family_perm e G List.perm_middle,←z]
    exact twins_bound e G _ K _ ne (by omega)

end
end Br4.Fold

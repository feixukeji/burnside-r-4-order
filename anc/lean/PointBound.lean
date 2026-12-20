import ModuloPoint

/-! The candidate for a profile is obtained by treating every triple as a doubled letter and a single letter. Killing this one vector suffices for the b_m bound. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

open Module Submodule
variable [Module.Finite F C]
def key (K D R : List A) := point e G (K++D) (K++R)

omit [Module.Finite F C] in
theorem key_member (K D R : List A) (big : 5≤D.length+R.length+K.length)
    (odd : (D.length+R.length)%2=1) :
    key e G K D R ∈ family e G (rawSlots K D R) := by
  have g := point_mem e G (K++D) (K++R) (by simp;omega) (by simp;omega)
  have h : (double K++K.map letter).Perm (triple K) := by
    clear big g
    induction K with
    | nil => rfl
    | cons a K ih =>
      rw [double_cons,List.map_cons,List.cons_append,List.cons_append,triple_cons]
      exact ((List.perm_middle.trans (ih.cons _)).cons _).cons _
  have p : (rawSlots [] (K++D) (K++R)).Perm (rawSlots K D R) := by
    change (double (K++D)++(K++R).map letter).Perm (double D++(triple K++R.map letter))
    rw [show double (K++D)=double K++double D from List.flatMap_append,List.map_append,
      ←List.append_assoc]
    refine List.Perm.trans ?_ ((h.append_right (R.map letter)).append_left (double D))
    simp only [List.append_assoc]
    have t : (double K++double D).Perm (double D++double K) := List.perm_append_comm
    simpa only [List.append_assoc] using t.append_right (K.map letter++R.map letter)
  exact (family_perm e G p).le g

omit [Module.Finite F C] in
lemma key_layout (a : A) (K D R : List A) (big : 5≤D.length+R.length+(a::K).length) :
    key e G (a::K) D R =
    hval e G a (K.map square++((a::K).map letter++(D.map square++R.map letter))) := by
  rw [key,List.cons_append,point_cons,List.map_append,List.map_append,List.append_assoc]
  apply hval_perm
  · have t : (D.map square++(a::K).map letter).Perm ((a::K).map letter++D.map square) :=
      List.perm_append_comm
    simpa only [List.append_assoc] using ((t.append_right (R.map letter)).append_left (K.map square))
  simp at big ⊢;omega

omit [Module.Finite F C] in
lemma last_zero (a : A) (u : Slot A) (L : List (Slot A))
    (h : 3≤L.length) (even : (u::L).length%2=0) (k : hval e G a (u::L)=0) :
    finrank F ↥(family e G (letter a::letter a::u::L)) ≤ Br4.b (L.length+2) := by
  erw [family_perm e G (List.perm_middle (l₁:=[letter a,letter a]) (a:=u) (l₂:=L))]
  exact modulo_last e G _ _ h even k

theorem key_bound (K D R : List A) (big : 5≤D.length+R.length+K.length)
    (odd : (D.length+R.length)%2=1) (non : K++D≠[]) (z : key e G K D R=0) :
    finrank F ↥(family e G (rawSlots K D R)) ≤ Br4.b (D.length+R.length) := by
  cases K with
  | nil =>
    cases D with
    | nil => contradiction
    | cons a D =>
      simp only [List.length_cons,List.length_nil,add_zero] at big odd
      refine (finrank_mono (fold_no_triples e G a D R (by omega))).trans ?_
      change hval e G a (D.map square++R.map letter)=0 at z
      have t : (D.map square++R.map letter).length=D.length+R.length := by simp
      generalize D.map square++R.map letter=L at z t ⊢
      cases L with
      | nil => simp at t;omega
      | cons u L =>
        rw [List.length_cons] at t
        rw [List.length_cons,show D.length+1+R.length=L.length+2 by omega]
        exact last_zero e G _ _ _ (by omega) (by simp;omega) z
  | cons a K =>
    rw [key_layout e G a K D R big] at z
    refine (finrank_mono (fold_all e G (a::K) D (L:=R.map letter)
      (by rw [List.length_map];omega) (by simp))).trans ?_
    have t : (D.map square++R.map letter).length=D.length+R.length := by simp
    generalize D.map square++R.map letter=L at z t ⊢
    cases L with
    | nil => simp at t;omega
    | cons u L =>
      rw [List.length_cons] at t
      rw [family_perm e G List.perm_middle,←t]
      have p : (K.map square++((a::K).map letter++u::L)).Perm
          (u::(K.map square++((a::K).map letter++L))) := by
        rw [←List.append_assoc,←List.append_assoc]
        exact List.perm_middle
      rw [hval_perm e G _ p (by simp at big ⊢;omega)] at z
      exact modulo_twins e G _ _ _ (by omega) (by omega) z

end
end Br4.Fold

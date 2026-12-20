import LineExchange

/-! The candidate indexed by a multiset of doubled letters. Reordering the doubled or single letters does not change it. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

def point : List A → List A → C
  | [], _ => 0
  | a::D, R => hval e G a (D.map square++R.map letter)

lemma point_cons (a : A) (D R : List A) :
    point e G (a::D) R=hval e G a (D.map square++R.map letter) := rfl

lemma point_order {D U R T : List A} (p : D.Perm U) (q : R.Perm T)
    (big : 5≤D.length+R.length) (odd : (D.length+R.length)%2=1) :
    point e G D R=point e G U T := by
  have k : point e G D R=point e G D T := by
    cases D with
    | nil => rfl
    | cons a D =>
      rw [point_cons,point_cons]
      exact hval_perm e G a ((q.map _).append_left _) (by simp at big ⊢;omega)
  rw [k]
  rw [q.length_eq] at big odd
  clear k q
  induction p with
  | nil => rfl
  | cons a p =>
    rw [point_cons,point_cons]
    exact hval_perm e G a ((p.map _).append_right _) (by simp at big ⊢;omega)
  | swap a b l =>
    rw [point_cons,point_cons,List.map_cons,List.map_cons,List.cons_append,List.cons_append]
    exact exchange e G _ _ (by simp at big ⊢;omega) (by simp at odd ⊢;omega)
  | trans p _ ih ik =>
    exact (ih big odd).trans (ik (by rw [←p.length_eq];exact big) (by rw [←p.length_eq];exact odd))

lemma expand_square (u : Slot A) (a : A) (L : List (Slot A)) :
    family e G (u::square a::L) ≤ family e G (u::letter a::letter a::L) := by
  classical
  obtain ⟨I,x,y,l,f,p,q,g,rfl⟩ := tag_pair (letter a) (letter a) L
  have k : (x::l).map (assign f x (square a)) = square a::l.map f := by
    rw [List.map_cons,assign_self,assign_off _ _ _ p.fresh.left]
  rw [←k,family_image]
  rintro _ ⟨v,m,rfl⟩
  rw [←join_read e G u p.insert g q m]
  have b := read_mem e G u f (p.insert.j_mem m)
  rw [List.map_cons,List.map_cons,q,g] at b
  exact b

lemma expand_squares (u : Slot A) (D : List A) (L : List (Slot A)) :
    family e G (u::(D.map square++L)) ≤ family e G (u::(double D++L)) := by
  induction D generalizing L with
  | nil => exact le_rfl
  | cons a D ih =>
    rw [List.map_cons,List.cons_append,double_cons,List.cons_append,List.cons_append]
    refine (expand_square e G _ _ _).trans ?_
    rw [family_perm e G ((Plane.insert_pair _ _ (List.Perm.refl (D.map square++L))).symm.cons _),
      family_perm e G ((Plane.insert_pair _ _ (List.Perm.refl (double D++L))).symm.cons _)]
    exact ih _

lemma point_mem (D R : List A) (big : 5≤D.length+R.length) (odd : (D.length+R.length)%2=1) :
    point e G D R ∈ family e G (rawSlots [] D R) := by
  cases D with
  | nil => exact Submodule.zero_mem _
  | cons a D =>
    have h := (line_spec e G a (L:=D.map square++R.map letter)
      (by simp at big ⊢;omega) (by simp at odd ⊢;omega)).mem
    rw [family_perm e G (List.perm_middle (l₁:=D.map square) (l₂:=R.map letter) (a:=letter a)
      |>.symm.cons _)] at h
    have t := expand_squares e G _ _ _ h
    rw [family_perm e G (List.perm_middle.cons _)] at t
    exact t

end
end Br4.Fold

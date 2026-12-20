import StripQuadratic

/-! A uniform list representative of the additional invisible direction.
Only three distinguished labels and the two orientations of an
arbitrary nonempty list are required. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x z t : I} {l s w r : List I}
set_option maxHeartbeats 1200000

abbrev support3 (x z t : I) (w : List I) := x::(w++[t,z])
def linearSix (x z t : I) (a : V I) :=
  frame [x,z] [t] a + frame [x] [z,t] a + frame [z,t] [x] a +
  frame [z] [t,x] a + frame [t,x] [z] a + frame [t] [x,z] a

omit [DecidableEq I] in
lemma short_eq (x z t : I) (a : V I) :
    shortP (wt [x]) (wt [z]) (wt [t]) a=linearSix x z t a := by
  simp only [shortP,linearSix,frame_eq,LV.mul_assoc,wt_wt,List.cons_append,List.nil_append]

omit [DecidableEq I] in
lemma support3_order (x z t : I) (w : List I) :
    (z::t::x::w).Perm (support3 x z t w) := by
  have g : [z,t,x].Perm [x,t,z] := by
    exact (List.Perm.swap t z [x]).trans ((List.Perm.swap x z []).cons t |>.trans (.swap _ _ _))
  exact (g.append_right w).trans ((List.perm_append_comm (l₁:=[t,z]) (l₂:=w)).cons x)

omit [DecidableEq I] in
lemma frame3 (q : (s++r).Perm [z,t,x]) (p : l.Perm w) :
    (s++l++r).Perm (support3 x z t w) := by
  have g := (q.append p).trans (support3_order x z t w)
  rw [List.append_assoc] at g ⊢
  exact (List.perm_append_comm.append_left _).trans g

lemma selected3 (q : (s++r).Perm [z,t,x]) (p : l.Perm w) (ne : w≠[]) :
    select (support3 x z t w) (frame s r (inc l)) = frame s r (wt l) := by
  have m : l≠[] := by intro e;subst l;exact ne (List.perm_nil.mp p.symm)
  rw [←select_perm (frame3 q p),select_frame,select_inc m]

lemma select_linear (x z t : I) (ne : w≠[]) :
    select (support3 x z t w) (linearSix x z t (inc w))=linearSix x z t (wt w) := by
  have k {s r : List I} (q : (s++r).Perm [z,t,x]) := selected3 q (List.Perm.refl _) ne
  unfold linearSix
  simp only [map_add (select _)]
  rw [k (by exact (List.perm_middle (l₁:=[z,t]) (l₂:=[]) (a:=x)).symm),
    k (by exact (List.perm_middle (l₁:=[z,t]) (l₂:=[]) (a:=x)).symm),
    k (.refl _),k (.refl _),k (List.perm_append_singleton _ [t,x]),k (s:=[t]) (r:=[x,z]) (List.perm_append_singleton _ [t,x])]

lemma select_extra (x z t : I) (p : l.Perm w) (ne : w≠[]) :
    select (support3 x z t w) (linearExtra x z t (inc l))=linearExtra x z t (wt l) := by
  have k {s r : List I} (q : (s++r).Perm [z,t,x]) := selected3 q p ne
  have right := (List.Perm.swap t x []).append_right [z]
  have g : [x,t,z].Perm [z,t,x] := right.trans (List.perm_append_singleton _ _)
  unfold linearExtra
  simp only [map_add (select _)]
  rw [k g,k g,k (.cons _ (.swap _ _ _)),k (.refl _),k (.refl _),
    k (s:=[]) (r:=[t,x,z]) (List.perm_append_singleton _ [t,x])]

omit [DecidableEq I] in
lemma extra_add (x z t : I) (a b : V I) :
    linearExtra x z t (a+b) = linearExtra x z t a + linearExtra x z t b := by
  simp only [linearExtra,map_add]
  exact (show ∀ a b c d e f g h i j k l : V I,
    a+b+(c+d)+(e+f)+(g+h+(i+j))+(k+l)=a+c+e+(g+i)+k+(b+d+f+(h+j)+l) by
      intros;ac_rfl) _ _ _ _ _ _ _ _ _ _ _ _

theorem witness_lists (nd : (support3 x z t w).Nodup) (ne : w≠[]) :
    witness x z t w +
      (linearSix x z t (wt w)+(linearExtra x z t (wt w)+linearExtra x z t (wt w.reverse))) ∈
      proper (support3 x z t w) := by
  have e := extra_reduce nd x z t w
  rw [extra_add,map_add,select_extra _ _ _ (.refl _) ne,select_extra _ _ _ (List.reverse_perm _) ne] at e
  change select (support3 x z t w) (obstruction (wt [x]) z t w) + _ ∈ _
  rw [obstruction,short_eq,map_add,select_linear x z t ne,add_add_add_comm,two,zero_add]
  exact e

end
end Br4.LV

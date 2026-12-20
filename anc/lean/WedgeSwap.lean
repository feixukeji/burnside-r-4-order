import TripleRelation

/-! The two orderings of a four-terminal pairing. Interchanging
consecutive entries in the indexing list changes exactly one term. -/
namespace Br4.LV
open Plane Port
open Plane.Tone (p t axis)
noncomputable section
variable {I : Type} [DecidableEq I] {x y a b : I} {l w s r : List I} {v : V I}
set_option maxHeartbeats 1000000

omit [DecidableEq I] in
lemma wedge_map_both {J : Type} (l : List I) (f : I → J) (g : J → J → F) :
    wedge (l.map f) g=wedge l (fun i j => g (f i) (f j)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,wedge,List.map_map,ih,Function.comp_def]

omit [DecidableEq I] in
lemma wedge_change (f : I → I → F) (s r : List I) (a b : I) :
    wedge (s++a::b::r) f + wedge (s++b::a::r) f = sym f a b := by
  induction s with
  | nil =>
    have k (u v x y z : F) : u+x+(y+z)+(v+y+(x+z))=u+v := by
      calc
        _ = u+v+(x+x)+(y+y)+(z+z) := by ac_rfl
        _ = _ := by simp [two]
    simp only [List.nil_append,wedge,List.map_cons,List.sum_cons,sym]
    exact k _ _ _ _ _
  | cons i s ih =>
    have e := (((List.Perm.swap a b r).append_left s).map (f i)).sum_eq
    rw [List.cons_append,List.cons_append,wedge,wedge,e,add_add_add_comm,two,zero_add,ih]

lemma event_map (w : List I) (f : Port I → Tone) (x y : I) :
    event (w.map (Equiv.swap x y)) f =
    event w (f ∘ Equiv.swap (actor x) (actor y)) := by
  have m (i : I) : Equiv.swap (actor x) (actor y) (actor i)=actor (Equiv.swap x y i) := by
    by_cases a : i=x
    · subst i;simp
    by_cases b : i=y
    · subst i;simp
    rw [Equiv.swap_apply_of_ne_of_ne (by simpa using a : actor i ≠ actor x)
      (by simpa using b : actor i ≠ actor y),Equiv.swap_apply_of_ne_of_ne a b]
  simp only [event,List.map_map,Function.comp_def,m,
    Equiv.swap_apply_of_ne_of_ne (show (basePoint : Port I)≠actor x by simp) (show basePoint ≠ actor y by simp),
    Equiv.swap_apply_of_ne_of_ne (show (tip : Port I)≠actor x by simp) (show tip ≠ actor y by simp)]

def crossRead (a b : I) (w : List I) (i j : Port I) :=
  event w (Plane.put (actor a) (actor b) p p (Plane.extra i j t t)) + term a b w i j

lemma cross_map (h : Remote a b x y) (w : List I) (i j : Port I) :
    crossRead a b (w.map (Equiv.swap x y)) i j =
    crossRead a b w (Equiv.swap (actor x) (actor y) i) (Equiv.swap (actor x) (actor y) j) := by
  simp only [crossRead,event_map,term,Plane.polar,Plane.extra,transport,
    Equiv.swap_apply_of_ne_of_ne (show actor a≠actor x by simp [h.xa]) (show actor a ≠ actor y by simp [h.xb]),
    Equiv.swap_apply_of_ne_of_ne (show actor b≠actor x by simp [h.ya]) (show actor b ≠ actor y by simp [h.yb])]
  rfl

lemma term_ident (a b x y : I) (w : List I) :
    term a b w (actor x) (actor y) = comb axis axis (w.map (Compare.tint a b x y true)) := by
  have e : (Plane.polar a b (Plane.extra (actor x) (actor y) t p)) ∘ actor = Compare.tint a b x y true := by
    funext i
    simp only [Compare.tint,Compare.tag,Function.comp_apply,Plane.polar,Plane.extra,Plane.put,actor.injEq]
    split_ifs <;> rfl
  rw [term,event,e];rfl

lemma sym_cross (ne : x ≠ y) (a b : I) (w : List I) :
    sym (crossRead a b w) (actor x) (actor y) = Compare.M a b x y (wt w) := by
  have same : Plane.extra (actor y) (actor x) t t = Plane.extra (actor x) (actor y) t t := by
    funext i
    simp only [Plane.extra,Plane.put];split_ifs <;> rfl
  have e : Compare.tint a b y x true = Compare.tint a b x y false := by
    funext i
    simp only [Compare.tint,Compare.tag,Function.comp_apply]
    split_ifs <;> first | rfl | grind
  rw [sym,crossRead,crossRead,same,add_add_add_comm,two,zero_add,term_ident,term_ident,e,
    add_comm,Compare.M_read]

lemma psi_as_wedge (h : TwoNew a b l) (w : List I) :
    (h.fresh.psi (column _ w)).toAdd = wedge (ports l) (crossRead a b w) :=
  wedge_eq (ports_nd h.nd) fun _ m _ k => h.fresh.four_read w m k

end
end Br4.LV

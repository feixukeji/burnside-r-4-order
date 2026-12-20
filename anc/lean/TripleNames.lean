import TriplesSound

/-! Give the six marked roles distinct names. All other actor
letters may occur in the increment, in their prescribed order. -/
namespace Br4.Triples
open LV Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {l w : List I} {x y : Tag} {g : Tag → I} {f : Test I}
set_option maxHeartbeats 1000000

def names (a b c d e f : I) (n : Tag) : I :=
  match n.val with
  | 0 | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | 5 => e
  | _ => f

def label (g : Tag → I) (w : List I) (n : Tag) := if n=0 then w else [g n]
def letters (g : Tag → I) (w : List I) := marks.map g ++ w

def Respects (f : Test I) (l : List I) (a b : I) :=
  ∀ v ∈ words l, f (tau a b v)=f v

structure Source (g : Tag → I) (w l : List I) : Prop where
  nd : l.Nodup
  layout : (letters g w).Perm l

omit [DecidableEq I] in
lemma Source.clean (s : Source g w l) : (marks.map g ++ w).Nodup := s.layout.nodup_iff.mpr s.nd
lemma is_mark (i : Tag) : i ∈ marks ↔ i≠0 := (show ∀ i : Tag, i ∈ marks ↔ i≠0 by decide) i

omit [DecidableEq I] in
lemma Source.inj (s : Source g w l) (ha : x≠0) (hb : y≠0) (e : g x=g y) : x=y :=
  List.inj_on_of_nodup_map (List.nodup_append.mp s.clean).1
    ((is_mark _).mpr ha) ((is_mark _).mpr hb) e

omit [DecidableEq I] in
lemma Source.present (s : Source g w l) (hx : x≠0) : g x ∈ l :=
  s.layout.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem ((is_mark _).mpr hx)))

omit [DecidableEq I] in
lemma Source.off (s : Source g w l) (hx : x≠0) : g x ∉ w := fun m =>
  (List.nodup_append.mp s.clean).2.2 _ (List.mem_map_of_mem ((is_mark _).mpr hx)) _ m rfl

omit [DecidableEq I] in
lemma Source.mask (s : Source g w l) (i : Tag) (h : i≠0) :
    ∃ a, a∈l ∧ label g w i=[a] ∧ ∀ j, a∈label g w j → j=i := by
  refine ⟨g i,s.present h,by simp [label,h],?_⟩
  intro j e
  by_cases k : j=0
  · simp [label,k,s.off h] at e
  exact (s.inj h k (by simpa [label,k] using e)).symm

lemma Source.exchange (s : Source g w l) (hx : x≠0) (hy : y≠0)
    (r : Respects f l (g x) (g y)) (v : W) :
    value (label g w) l f (v.map (Equiv.swap x y))=value (label g w) l f v := by
  let p := Equiv.swap (g x) (g y)
  have eq (j : Tag) : (label g w j).map p = label g w (Equiv.swap x y j) := by
    by_cases a : j=x
    · subst j;simp [label,p,hx,hy]
    by_cases b : j=y
    · subst j;simp [label,p,hx,hy]
    rw [Equiv.swap_apply_of_ne_of_ne a b]
    by_cases k : j=0
    · subst j
      have e : Block.Apart (g x) (g y) w := apart_of_not (s.off hx) (s.off hy)
      simp [label,p,e.fixed]
    have d : g j ≠ g x := fun e => a (s.inj k hx e)
    have t : g j ≠ g y := fun e => b (s.inj k hy e)
    simp [label,p,k,Equiv.swap_apply_of_ne_of_ne d t]
  have q := EndTest.swap_perm s.nd (s.present hx) (s.present hy)
  have h := rename_select p (Equiv.swap_apply_self _ _) l (mon (label g w) v)
  rw [mon_map _ _ _ eq,select_perm q] at h
  rw [value,value,←h]
  exact r _ (select_mem _ _)

theorem Source.setup (s : Source g w l) (k : proper l ≤ LinearMap.ker f)
    (a : Respects f l (g 1) (g 2)) (b : Respects f l (g 2) (g 3))
    (c : Respects f l (g 4) (g 5)) (d : Respects f l (g 5) (g 6)) :
    Local (label g w) l f :=
  ⟨s.nd,s.mask,k,s.exchange (by decide) (by decide) a,s.exchange (by decide) (by decide) b,
    s.exchange (by decide) (by decide) c,s.exchange (by decide) (by decide) d⟩

end
end Br4.Triples

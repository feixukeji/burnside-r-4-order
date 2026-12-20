import TripleNames

/-! Project each of the four sides to the full word in the
unmarked labels. An empty block uses the constant term. -/
namespace Br4.Triples
open LV
noncomputable section
variable {I : Type} [DecidableEq I] {l w : List I} {g : Tag → I} {f : Test I}
set_option maxHeartbeats 1200000

def middle (w : List I) : W := if w=[] then [] else [0]
def pattern (a b c d e f : I) (w : List I) : V I :=
  wt ([a,b]++w++[d,e,f,c]) + (wt ([c]++w++[d,e,f,a,b]) +
  (wt ([d,e]++w++[a,b,c,f]) + wt ([f]++w++[a,b,c,d,e])))

omit [DecidableEq I] in
lemma mon_segment (g : Tag → I) (w : List I) (s : W) (e : (0:Tag) ∉ s) :
    mon (label g w) s=wt (s.map g) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.mem_cons,not_or] at e
    rw [mon_cons,ih e.2,label,if_neg (Ne.symm e.1),inc_one,wt_wt,List.singleton_append,List.map_cons]

lemma mon_middle (g : Tag → I) (w : List I) : select w (mon (label g w) (middle w)) = wt w := by
  by_cases h : w=[]
  · subst w;rw [middle,if_pos rfl,mon_nil,select_wt,if_pos (.refl _)]
  rw [middle,if_neg h,mon_one,label,if_pos rfl,select_inc h]

omit [DecidableEq I] in
lemma Source.place (s : Source g w l) (a b : W) (q : (a++b).Perm marks) :
    (a.map g ++ w ++ b.map g).Perm l := by
  have k : (a.map g++b.map g++w).Perm l := by
    have h := (q.map g).append_right w
    rw [List.map_append] at h
    exact h.trans s.layout
  rw [List.append_assoc] at k ⊢
  exact (List.perm_append_comm.append_left _).trans k

lemma Source.read (s : Source g w l) (f : Test I) (a b : W) (q : (a++b).Perm marks) :
    value (label g w) l f (a++middle w++b) = f (wt (a.map g ++ w ++ b.map g)) := by
  have m : (0:Tag) ∉ a++b := mt q.mem_iff.mp (by decide)
  simp only [List.mem_append,not_or] at m
  rw [value,mon_app,mon_app,mon_segment _ _ _ m.1,mon_segment _ _ _ m.2,
    ←frame_eq,←select_perm (s.place a b q),select_frame,mon_middle,frame_wt]

lemma Source.eval (s : Source g w l) (f : Test I) :
    ((goal (middle w)).map (value (label g w) l f)).sum =
      f (pattern (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) w) := by
  rw [goal,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
    List.map_singleton,List.sum_singleton,s.read _ _ _ (by decide),s.read _ _ _ (by decide),
    s.read _ _ _ (by decide),s.read _ _ _ (by decide),pattern,map_add,map_add,map_add]
  rfl

end
end Br4.Triples

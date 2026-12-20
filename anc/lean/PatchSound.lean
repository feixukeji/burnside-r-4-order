import PatchData
import ListDual

/-! A successful finite reduction gives an identity for every legal
reading satisfying the stated vanishing and symmetry conditions. -/
namespace Br4.Patch
open Marks
variable {I : Type} [DecidableEq I]
abbrev B := Multiplicative LV.F
set_option maxHeartbeats 900000
noncomputable section

def val (b : Tag → List I) (f : Marks.E I B) (w : W) := (Block.read b f w).toAdd

lemma pairs_zero (g : W → LV.F) (v : Row) (ok : pairs v=true) :
    (v.map g).sum = 0 := by
  induction v using pairs.induct with
  | case1 => rfl
  | case2 => contradiction
  | case3 a t ih =>
    rw [pairs,if_pos rfl] at ok
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih ok,add_zero,LV.two]
  | case4 a b t ne => simp [pairs,ne] at ok

lemma reduced (g : W → LV.F) {marks : W} {adj : Bool}
    (bad : ∀ w, discard marks adj w=true → g w=0)
    (sym : ∀ w, g (w.map flip) = g w) (v : Row) :
    ((v.filterMap (reduce marks adj)).map g).sum = (v.map g).sum := by
  induction v with
  | nil => rfl
  | cons w v ih =>
    by_cases b : discard marks adj w=true
    · rw [List.filterMap_cons,show reduce marks adj w=none by simp [reduce,b]]
      simpa [bad w b] using ih
    by_cases e : w.idxOf Y < w.idxOf X
    · simp [reduce,b,e,sym,ih]
    simp [reduce,b,e,ih]

variable (b : Tag → List I) (f : Marks.E I B)
lemma terms_zero (p : Cut) : ((terms p).map (val b f)).sum = 0 := by
  rw [terms,List.map_map]
  exact congrArg Multiplicative.toAdd (Block.relation b f p.1 p.2.1 p.2.2)

lemma sound {marks : W} {adj : Bool} {cuts : List Cut} {goal : Row}
    (bad : ∀ w, discard marks adj w=true → val b f w=0)
    (sym : ∀ w, val b f (w.map flip)=val b f w)
    (ok : check marks adj cuts goal=true) : (goal.map (val b f)).sum = 0 := by
  let r := reduce marks adj
  let m := fun p => (terms p).filterMap r
  let v := goal.filterMap r ++ cuts.flatMap m
  have z := pairs_zero (val b f) (v.mergeSort ordered) ok
  rw [((List.mergeSort_perm v ordered).map _).sum_eq] at z
  have k (l : List Cut) : ((l.flatMap m).map (val b f)).sum = 0 := by
    induction l with
    | nil => rfl
    | cons p s ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,add_zero]
      exact (reduced _ bad sym _).trans (terms_zero b f p)
  unfold v at z
  rw [List.map_append,List.sum_append,k,add_zero] at z
  exact (reduced _ bad sym goal).symm.trans z

end
end Br4.Patch

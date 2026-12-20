import SpreadShuffles

/-! The two-actor end test of Section 3. Among the two selected
actors there can be arbitrary unselected positions. An unselected
position before the first one or after the second makes the test zero. -/
namespace Br4.EndTest
open Scalar
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

def score (s : W) : F :=
  if occ s = 2 then bit (!((shape s).foldl step init).2.1) else 0
def compute (s w t : W) := spread w (onto fun z => score (s++z++t))
def check := (List.range 3).all fun i => (List.range (3-i)).all fun j =>
  (patterns i).all fun s => (patterns j).all fun w => (patterns (2-i-j)).all fun t =>
    compute s w t == 0

lemma passed : check = true := by decide +kernel
lemma same_score {s t : W} (h : Same s t) : score s = score t := by
  simp only [score,occ,h.2.1,h.2.2]

lemma stable (s t : W) : Stable (onto fun z => score (s++z++t)) := by
  intro a b c d u v h k l
  simp only [onto,h.1,k.1,l.1,same_score (((same s).append ((h.append k).append l)).append (same t))]

theorem vanish (s w t : W) : compute s w t = 0 := by
  by_cases h : occ s + occ w + occ t = 2
  · obtain ⟨p,hp,sp,_⟩ := compress s
    obtain ⟨u,hu,wu,hw⟩ := compress w
    obtain ⟨v,hv,tv,_⟩ := compress t
    have a := List.all_eq_true.mp passed (occ s) (List.mem_range.mpr (by omega))
    have b := List.all_eq_true.mp a (occ w) (List.mem_range.mpr (by omega))
    rw [show 2-occ s-occ w=occ t by omega] at b
    have z : compute p u v = 0 := beq_iff_eq.mp
      (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp b p hp) u hu) v hv)
    have e : (fun z => score (s++z++t)) = (fun z => score (p++z++v)) :=
      funext (fun z => same_score ((sp.append (same z)).append tv))
    rw [compute,e,hw _ (stable _ _)]
    exact z
  · refine (spread_congr _ _ _ ?_).trans (spread_zero _)
    intro a b c p
    have z : occ (s++(a++b++c)++t) ≠ 2 := by
      rw [occ_append,occ_append,occ_perm p];exact h
    simp only [onto,score,if_neg z,ite_self]

variable {I : Type*} [DecidableEq I]
def mark (x y j : I) : Color := if j=x ∨ j=y then some true else none
def test (x y : I) (l : List I) := Multiplicative.ofAdd (score (l.map (mark x y)))

theorem legal (x y : I) (s w t : List I) (hw : w.Nodup) :
    ((Marks.shuffles w).map (fun v => test x y (s++v++t))).prod = 1 := by
  have e := vanish (s.map (mark x y)) (w.map (mark x y)) (t.map (mark x y))
  rw [compute,spread_map] at e
  have z : ((Marks.shuffles w).map (fun v => score ((s++v++t).map (mark x y)))).sum = 0 := by
    rw [shuffle_sum w hw]
    refine Eq.trans (congrArg (spread w) ?_) e
    funext a b c
    simp [onto]
  apply Multiplicative.toAdd.injective
  simpa only [toAdd_prod,List.map_map,Function.comp_def,test,toAdd_ofAdd,toAdd_one] using z

theorem allowed {n : ℕ} (x y : Fin (n+1)) : Marks.allowed (Cubic.letters n) (test x y) := by
  constructor
  · intro w _
    unfold test
    rw [←ofAdd_add,CharTwo.add_self_eq_zero,ofAdd_zero]
  intro s w t h
  exact legal x y s w t (List.nodup_append.mp (List.nodup_append.mp
    (h.nodup_iff.mpr (List.nodup_cons.mp (Cubic.nod n)).2)).1).2.1

end Br4.EndTest

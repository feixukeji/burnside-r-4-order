import EndValues
import CubicParity

/-! For a list of distinct actors, the positional three-column
recursion computes exactly the cubic shuffle with multiplicity. -/
namespace Br4.Scalar
open Marks
variable {I : Type*} [DecidableEq I]
set_option maxHeartbeats 800000

omit [DecidableEq I] in
lemma original_sum (s : List I) (f : Test I) :
    original s f = ((subwords s).map (fun l => useAll l f)).sum := by
  induction s generalizing f with
  | nil => simp [original,subwords,subs,useAll]
  | cons i s ih =>
    rw [original_cons,ih,ih,subwords_sum];rfl

lemma shuffle_sum (w : List I) (hw : w.Nodup) (f : List I → F) :
    ((shuffles w).map f).sum = spread w (onto f) := by
  let test := fun l => if (l : List I).Perm w then f l else 0
  have expr : ((shuffles w).map f).sum = original w (onto test) := by
    rw [original_eq,shuffles]
    suffices ∀ l : List (List I), ((l.filter (fun v => decide (v.Perm w))).map f).sum =
        (l.map test).sum from this _
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => by_cases k : a.Perm w <;> simp [k,test] at ih ⊢ <;> assumption
  have small (t : List I) (l : t.length<w.length) :
      useAll t (onto test) = 0 := by
    refine (use_congr _ _ _ ?_).trans (use_zero _)
    intro a b c m
    have no : ¬ (a++b++c).Perm w := by
      intro k
      have sub : w ⊆ t := by
        intro j hj
        have z := k.mem_iff.mpr hj
        simpa only [List.mem_append,or_assoc] using (show j ∈ t from
          (m.1 j).mpr (by simpa only [List.mem_append,or_assoc] using z))
      exact l.not_ge (hw.subperm sub).length_le
    simp only [onto,test,if_neg no,ite_self]
  have eq : original w (onto test) = useAll w (onto test) := by
    by_cases he : w=[]
    · rw [original_sum,he];simp [subwords,subs]
    obtain ⟨s,e,m⟩ := Block.proper w he
    have z : ((s.map (fun l => useAll l (onto test))).sum) = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      exact small t (m t ht)
    rw [original_sum,subwords,e,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
      z,zero_add,List.map_singleton,List.sum_singleton,small []
        (List.length_pos_iff.mpr he),zero_add]
  rw [expr,eq,←use_exact]
  apply use_congr
  intro a b c m
  have h : (a++b++c).Perm w ↔ a.length+b.length+c.length=w.length := by
    refine ⟨fun p => by simpa only [List.length_append] using p.length_eq,?_⟩
    intro l
    have sub : w ⊆ a++b++c := fun j hj => by
      simpa only [List.mem_append,or_assoc] using (m.1 j).mp hj
    exact ((hw.subperm sub).perm_of_length_le (by rw [List.length_append,List.length_append,l])).symm
  simp only [level,onto,test,h]
  split_ifs <;> rfl

end Br4.Scalar

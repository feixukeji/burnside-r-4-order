import MaskSum

/-! The scalar in Lemma 13. Sum over all choices of labels. Only pairs
and quadruples contribute, and on each choice the greatest label is
distinguished. All surjections retain the order in their three columns. -/
namespace Br4.Scalar
open Finset
variable {r : ℕ} {s w t : List (Fin r)}
set_option maxHeartbeats 800000

def selected (f : Fin r → Bool) := univ.filter (fun i => f i)
def paint (f : Fin r → Bool) (i : Fin r) : Color :=
  if f i then some (decide (∀ j, f j = true → j ≤ i)) else none

def functional (w : List (Fin r)) : F := ∑ f : Fin r → Bool, score (w.map (paint f))

lemma shape_paint (f : Fin r → Bool) (l : List (Fin r)) :
    shape (l.map (paint f)) = l.map f := by
  rw [shape,List.map_map]
  apply List.map_congr_left
  intro i _
  simp [paint]
  cases f i <;> rfl

lemma occ_zero (f : Fin r → Bool) (l : List (Fin r)) :
    occ (l.map (paint f)) = 0 ↔ noneSet (l.map f) = true := by
  simp [occ,flags,noneSet,List.filterMap_eq_nil_iff,List.all_eq_true,paint]

lemma hot_sum (f : Fin r → Bool) (l : List (Fin r)) :
    hot (l.map (paint f)) =
      (l.map (fun i => if f i = true ∧ (∀ j, f j = true → j ≤ i) then (1:F) else 0)).sum := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases h : f j = true <;> simp [hot,flags,paint,h,bit] at ih ⊢ <;> exact ih

lemma hot_append (u v : W) : hot (u++v) = hot u + hot v := by
  simp [hot,flags]

lemma hot_one (f : Fin r → Bool) (p : w.Perm (List.finRange r)) (h : (selected f).Nonempty) :
    hot (w.map (paint f)) = 1 := by
  rw [hot_sum, (p.map _).sum_eq,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  let m := (selected f).max' h
  have hm : f m = true := (mem_filter.mp ((selected f).max'_mem h)).2
  have top (j : Fin r) (hj : f j = true) : j ≤ m :=
    le_max' (selected f) j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  rw [sum_eq_single m]
  · exact if_pos ⟨hm,top⟩
  · intro j _ ne
    exact if_neg (fun a => ne (le_antisymm (top j a.1) (a.2 _ hm)))
  · simp

lemma answer_eq (p : (s++w++t).Perm (List.finRange r)) (f : Fin r → Bool) :
    answer (s.map (paint f)) (w.map (paint f)) (t.map (paint f)) =
      block s.length w.length ((s++w++t).map f) := by
  have a : ((s++w++t).map f).take s.length = s.map f := by
    simp
  have b : ((s++w++t).map f).drop (s.length+w.length) = t.map f := by
    simpa using List.drop_left (l₁:=(s++w).map f) (l₂:=t.map f)
  have c : (((s++w++t).map f).drop s.length).take w.length = w.map f := by
    rw [List.append_assoc,List.map_append,←List.length_map (f:=f) (as:=s),
        List.drop_left,List.map_append,←List.length_map (f:=f) (as:=w),List.take_left]
  rw [answer,block,a,b,c,shape_paint]
  simp only [Bool.and_eq_true,←occ_zero]
  split
  · rename_i e
    by_cases non : (selected f).Nonempty
    · have z := hot_one f p non
      have zz (u : W) (hu : occ u = 0) : hot u = 0 := by
        have e := List.length_eq_zero_iff.mp hu
        simp [hot,e]
      rw [List.map_append,List.map_append,hot_append,hot_append,zz _ e.1,zz _ e.2,
          zero_add,add_zero] at z
      rw [z,one_mul]
    · have z : occ (w.map (paint f)) = 0 := by
        rw [occ_zero,noneSet,List.all_eq_true]
        intro y hy
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
        have hf : f j ≠ true := fun g => non ⟨j,mem_filter.mpr ⟨mem_univ _,g⟩⟩
        simp [hf]
      rw [←shape_paint,no_response (by omega) (by omega),mul_zero]
  · rfl

theorem scalar (p : (s++w++t).Perm (List.finRange r)) :
    spread w (onto fun z => functional (s++z++t)) = parity w.length := by
  let P (f : Fin r → Bool) : Test (Fin r) := onto (fun z => score ((s++z++t).map (paint f)))
  have eq : (onto fun z => functional (s++z++t)) =
      (fun a b c => ∑ f, P f a b c) := by
    funext a b c
    simp only [P,onto,functional]
    split <;> simp
  rw [eq,spread_sum]
  have aux (f : Fin r → Bool) :
      spread w (P f) = block s.length w.length ((s++w++t).map f) := by
    rw [←answer_eq p,←local_formula,localSum,spread_map]
    unfold P
    apply congrArg (spread w)
    funext a b c
    simp [onto]
  simp only [aux]
  rw [sum_masks p,List.length_append,List.length_append,sum_block]

end Br4.Scalar

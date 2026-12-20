import PolarExpansion

/-! Complete polarization in the actual deletion kernel. The expansion
lists the bijections within each block once each, even when the block
factorial is even. -/
namespace Br4.Polar
open Burnside Subgroup Lists
variable {s i n : ℕ}
set_option maxHeartbeats 1000000

def coord (i : ℕ) (l : Letters n) : layer n i :=
  if h : l.length=i+1 then ⟨_,mem_map_of_mem _ (Probes.eval_mem h)⟩ else 1

lemma coord_val {l : Letters n} (h : l.length=i+1) :
    (coord i l).val = q (i+1) (evalList l) := by rw [coord,dif_pos h]

lemma erase_list (l : Letters n) (j : Fin n) :
    Br4.erase n j.val (evalList l) = if j ∈ l then 1 else evalList l := by
  have fix (k : Fin n) : Br4.erase n j.val (x k) = if k=j then 1 else x k := by
    simp [Br4.erase,Fin.ext_iff]
  cases l with
  | nil => simp [evalList]
  | cons a t =>
    rw [evalList,List.foldl_map]
    change Br4.erase n j.val (Marks.act x (x a) t) = _
    by_cases h : a=j
    · subst a
      rw [Marks.act_map,fix,if_pos rfl,Marks.act_one,if_pos List.mem_cons_self]
    · rw [Marks.act_deleted _ _ j _ ((fix _).trans (if_neg h)) fix t]
      simp only [List.mem_cons,Ne.symm h,false_or]
      rfl

lemma erase_coord (l : Letters n) (h : l.length=i+1) (j : Fin n) :
    induce i (Br4.erase n j.val) (coord i l) = if j ∈ l then 1 else coord i l := by
  apply Subtype.ext
  rw [coord,dif_pos h]
  change q (i+1) (Br4.erase n j.val (evalList l)) = _
  rw [erase_list]
  split
  · exact map_one _
  · rfl

lemma keep_coord (l : Letters (i+1)) (len : l.length=i+1) :
    keep (i+1) i (i+1) (coord i l) =
      if l.Perm (List.finRange (i+1)) then coord i l else 1 := by
  by_cases h : l.Perm (List.finRange (i+1))
  · rw [if_pos h]
    apply keep_fixed
    intro j hj
    exact (erase_coord _ len ⟨j,hj⟩).trans (if_pos (h.mem_iff.mpr (List.mem_finRange _)))
  · rw [if_neg h]
    have miss : ∃ j : Fin (i+1), j ∉ l := by
      by_contra! hit
      exact h (((List.nodup_finRange _).subperm (fun j _ => hit j)).perm_of_length_le
        (by rw [List.length_finRange,len])).symm
    obtain ⟨j,hj⟩ := miss
    have stable := (erase_coord _ len j).trans (if_neg hj)
    have earlier (k : ℕ) (hk : k ≤ i+1) :
        keep (i+1) i k (coord i l) = coord i l ∨ keep (i+1) i k (coord i l) = 1 := by
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [keep,MonoidHom.comp_apply]
        rcases ih (by omega) with e|e
        · rw [e]
          have d : induce i (Br4.erase (i+1) k) (coord i l) =
              if (⟨k,hk⟩:Fin (i+1)) ∈ l then 1 else coord i l := erase_coord _ len ⟨k,hk⟩
          simp only [difference,MonoidHom.coe_mk,OneHom.coe_mk,d]
          split <;> simp
        · exact Or.inr ((congrArg _ e).trans (map_one _))
    rcases earlier _ le_rfl with e|e
    · have a := Engel.keep_lands (i+1) i (coord i l)
      rw [e] at a
      exact e.trans (stable.symm.trans (a _ j.isLt))
    · exact e

def choices (p : Fin (i+1) → Fin s) (z : Inputs s i) :=
  (variants p i z).filter (fun l => decide (l.Perm (List.finRange (i+1))))

lemma choices_nodup (p : Fin (i+1) → Fin s) (z : Inputs s i) :
    (choices p z).Nodup := (variants_nodup _ _).filter _

lemma choices_iff (p : Fin (i+1) → Fin s) (z : Inputs s i) (l : Letters (i+1)) :
    l ∈ choices p z ↔ l.map p = inputsList s i z ∧ l.Perm (List.finRange (i+1)) := by
  simp only [choices,List.mem_filter,mapped,decide_eq_true_eq]

def polar (p : Fin (i+1) → Fin s) : layer s i →* Marks.multilinear (i+1) :=
  ((keep (i+1) i (i+1)).comp (induce i (expand p))).codRestrict _
    (fun _ => Engel.keep_lands _ _ _)

lemma unprojected (p : Fin n → Fin s) (z : Inputs s i) :
    induce i (expand p) (entry s i z) = ((variants p i z).map (coord i)).prod := by
  apply Subtype.ext
  change q (i+1) (expand p (word s i z)) =
    (layer n i).subtype (((variants p i z).map (coord i)).prod)
  rw [expansion,map_list_prod,map_list_prod,List.map_map,List.map_map]
  exact congrArg List.prod (List.map_congr_left (fun w hw => (coord_val (vlen hw)).symm))

theorem formula (p : Fin (i+1) → Fin s) (z : Inputs s i) :
    (polar p (entry s i z)).val = ((choices p z).map (coord i)).prod := by
  change keep (i+1) i (i+1) (induce i (expand p) (entry s i z)) = _
  rw [unprojected,map_list_prod,List.map_map,choices]
  suffices aux : ∀ l : List (Letters (i+1)), (∀ w ∈ l, w.length=i+1) →
      (l.map (⇑(keep (i+1) i (i+1)) ∘ coord i)).prod =
      ((l.filter (fun w => decide (w.Perm (List.finRange (i+1))))).map (coord i)).prod from
    aux _ (fun _ h => vlen h)
  intro l
  induction l with
  | nil => intro; rfl
  | cons w l ih =>
    intro h
    rw [List.map_cons,List.prod_cons,Function.comp_apply,keep_coord _ (h _ List.mem_cons_self),
        ih (fun _ h' => h _ (List.mem_cons_of_mem _ h')),List.filter_cons]
    simp only [decide_eq_true_eq]
    split <;> simp

theorem other (p : Fin (i+1) → Fin s) (z : Inputs s i)
    (h : ¬(inputsList s i z).Perm ((List.finRange (i+1)).map p)) :
    polar p (entry s i z) = 1 := by
  have nil : choices p z = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨e,hp⟩ := (choices_iff _ _ _).mp hw
    rw [←e] at h
    exact h (hp.map p)
  apply Subtype.ext
  rw [formula,nil]
  rfl

end Br4.Polar

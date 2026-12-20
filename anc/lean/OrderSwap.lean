import FourSelection

/-! Swapping two adjacent priorities. The comparison changes
precisely for a separated pair not preceded by another selected label. -/
namespace Br4.Compare
open LV
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] {l s t o w : List I} {u : V I} {x y a b c d : I}
set_option maxHeartbeats 1000000

lemma win_swap (m : w.Disjoint l) (s t : List I) (x y : I) :
    win w l (s++x::y::t) + win w l (s++y::x::t) =
      if ((x ∈ w ∧ y ∈ l) ∨ (y ∈ w ∧ x ∈ l)) ∧ s.Disjoint (w++l) then 1 else 0 := by
  induction s with
  | nil =>
    have h : x ∈ w → x ∉ l := fun g k => m g k
    have k : y ∈ w → y ∉ l := fun g e => m g e
    simp only [List.nil_append,List.disjoint_nil_left,and_true,win]
    split_ifs <;> first | rfl | decide | exact add_zero _ | exact zero_add _ | exact two _ | tauto
  | cons i s ih =>
    simp only [List.cons_append,win,List.disjoint_cons_left,List.mem_append]
    by_cases a : i ∈ w
    · simp [a,two]
    by_cases b : i ∈ l
    · simp [a,b]
    simp [a,b,ih]

lemma win_pair (m : (s++x::y::t).Nodup) (ad : a≠d) :
    win [a] [d] (s++x::y::t) + win [a] [d] (s++y::x::t) =
      if (a=x ∧ d=y) ∨ (a=y ∧ d=x) then 1 else 0 := by
  rw [win_swap (by simp [ad.symm])]
  have z := (pair_apart m).1
  simp only [List.mem_singleton]
  have left : s.Disjoint [x,y] := by
    intro i hi j
    simp [(z i hi).1,(z i hi).2] at j
  have right : s.Disjoint [y,x] := by
    intro i hi j
    simp [(z i hi).1,(z i hi).2] at j
  split_ifs <;> first | rfl | grind [List.singleton_append]

lemma simple_eq (h : Plane.Fresh x y l) (q : (a::s++[d]).Perm (x::y::l)) :
    Plane.event (a::s++[d]) (Plane.simple x y) =
      if (a=x ∧ d=y) ∨ (a=y ∧ d=x) then 1 else 0 := by
  by_cases first : a ∈ l
  · have g := h.apart _ (List.Subset.refl _) a first
    rw [List.cons_append,h.fail_first first,if_neg (by tauto)]
  by_cases last : d ∈ l
  · have g := h.apart _ (List.Subset.refl _) d last
    rw [h.fail_last last,if_neg (by tauto)]
  have u : a=x ∨ a=y := by simpa [first] using q.mem_iff.mp (show a ∈ a::s++[d] by simp)
  have v : d=x ∨ d=y := by simpa [last] using q.mem_iff.mp (show d ∈ a::s++[d] by simp)
  have ne := ends_ne (q.nodup_iff.mpr h.full)
  rcases u with e|e <;> rcases v with g|g <;> subst a d
  · contradiction
  · rw [if_pos (by simp)]
    exact h.live (((List.perm_append_singleton y s).cons x).symm.trans q).cons_inv.cons_inv
  · rw [if_pos (by simp)]
    have p := ((((List.perm_append_singleton x s).cons y).symm.trans q).trans
      (List.Perm.swap _ _ _)).cons_inv.cons_inv
    exact (h.reverse_case p).2
  · contradiction

lemma ends_out (p : Pair x y l) (q : (a::s++[d]).Perm l) :
    ends x y (wt (a::s++[d])) = if (a=x ∧ d=y) ∨ (a=y ∧ d=x) then 1 else 0 := by
  obtain ⟨r,k,_⟩ := p.expose
  have h : TwoNew x y r := ⟨k.nodup_iff.mpr p.nd⟩
  have e := h.score (q.trans k.symm)
  rw [h.fresh.ends_col] at e
  rw [ends_wt,←e,toAdd_ofAdd]
  exact simple_eq h.fresh (q.trans k.symm)

theorem B_change (nd : (s++x::y::t).Nodup) (m : u ∈ words (s++x::y::t)) :
    B (s++x::y::t) u + B (s++y::x::t) u = ends x y u := by
  refine eq_on (f:=B (s++x::y::t)+B (s++y::x::t)) m ?_
  intro w q
  have k := q.length_eq
  obtain ⟨a,v,d,rfl⟩ := outside (w:=w) (by simp at k;omega)
  have p : Pair x y (s++x::y::t) :=
    ⟨nd,by simp,by simp,fun e =>
      (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (by simp [e])⟩
  rw [LinearMap.add_apply,B_word,B_word,B_eq,B_eq,ends_out p q]
  exact win_pair nd (ends_ne (q.nodup_iff.mpr nd))

end
end Br4.Compare

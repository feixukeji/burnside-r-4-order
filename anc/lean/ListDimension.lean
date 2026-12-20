import PairRanks

/-! Exact multilinear dimensions. The rank in the path image
and the rank in the ordinary quotient are both determined. -/
namespace Br4.LV
open Submodule Module
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {o l : List I}
set_option maxHeartbeats 1250000

lemma TwoNew.upper_step (h : TwoNew x y o) (m : 2≤o.length) :
    imageRank (x::y::o) + defect (o.length+3) ≤
      imageRank (x::o) + (if (o.length+2)%4=3 then 0 else 1) +
      (if (o.length+2)%4=0 then imageRank (x::o) else imageRank (x::o) + defect (o.length+2)) +
      imageRank o + 1 := by
  have k := h.rank_K (by intro g;simp [g] at m)
  have s := h.rank_S m
  have j₀ := h.rank_J m
  rw [diagonal_add h.insert.nd (by simp),List.length_cons] at j₀
  have z := h.rank_all
  rw [dim_def,diagonal_add h.clean (by simp),List.length_cons,List.length_cons] at z
  rw [show o.length+1+1=o.length+2 by omega] at j₀
  rw [show o.length+1+1+1=o.length+3 by omega] at z
  omega

lemma small_eq (nd : l.Nodup) (lo : 1≤l.length) (hi : l.length≤3) :
    imageRank l=b (l.length+1) := by
  have a := words_bound l
  have k := split_rank l
  refine le_antisymm ?_ (lower_image nd)
  have low := lower_image nd
  interval_cases h : l.length
  · change _ ≤ 1 at a
    rw [show b (1+1)=1 by decide];omega
  · change _ ≤ 2 at a
    rw [show b (2+1)=2 by decide];omega
  · change _ ≤ 6 at a
    rw [show b (3+1)=5 by decide]
    have z : finrank F (Q l) ≠ 0 := mt Submodule.finrank_eq_zero.mp
      (by rw [small_Q nd (by omega) (by omega)];exact three_rel nd h)
    omega

lemma corrections (m : ℕ) (big : 2 ≤ m) (a : ℕ) :
    (if (m+2)%4=3 then 0 else 1) + (if (m+2)%4=0 then a else a+defect (m+2)) + 1 =
      a + 1 + (if (m+1)%2=1 then 1 else 0) + defect (m+3) := by
  unfold defect;split_ifs <;> omega

theorem exact_image (nd : l.Nodup) (lo : 1≤l.length) :
    imageRank l = b (l.length+1) := by
  induction l using WellFounded.induction (InvImage.wf List.length Nat.lt_wfRel.wf) with
  | h l ih =>
    by_cases small : l.length≤3
    · exact small_eq nd lo small
    match l with
    | [] | [_] => simp at small
    | x::y::o =>
      have h : TwoNew x y o := ⟨nd⟩
      have n : 2≤o.length := by simp at small;omega
      have a := ih (x::o) (by change (x::o).length < _;simp) h.insert.nd (by simp)
      have c := ih o (by change o.length < _;simp) h.nd (by omega)
      have s := h.upper_step n
      rw [a,c,List.length_cons] at s
      have e := corrections o.length n (b (o.length+2))
      have k := Plane.recur_b (o.length+1) (by omega)
      have t := lower_image nd
      rw [List.length_cons,List.length_cons] at t ⊢
      rw [show o.length+1+1=o.length+2 by omega] at s
      rw [show o.length+1+2=o.length+3 by omega,show o.length+1+1=o.length+2 by omega] at k
      rw [show o.length+1+1+1=o.length+3 by omega] at t ⊢
      omega

theorem exact_dim (nd : l.Nodup) (lo : 1≤l.length) :
    dim l = b (l.length+1) + defect (l.length+1) := by
  rw [diagonal_add nd lo,exact_image nd lo]

theorem exact_plus (nd : l.Nodup) (lo : 4≤l.length) :
    dimPlus l = b (l.length+1) + if l.length%2=0 then 1 else 2 := by
  have h := exact_dim nd (by omega)
  have g := dim_def l
  unfold dimPlus
  by_cases r : l.length%4=2
  · have eq : rel l=plus l :=
      le_antisymm (rel_of_plus le_rfl (cube_zero_three nd lo r)) (plus_rel _)
    rw [eq] at g
    rw [h] at g
    unfold defect at g
    split_ifs at g ⊢ <;> omega
  have ne : cubic l ∉ plus l := by
    intro k
    have z := Compare.plus_zero nd (by omega) k
    have v := Compare.same_order nd (by omega)
    rw [v.1,v.2,Compare.bVal,Compare.lVal] at z
    split_ifs at z <;> first | omega | exact absurd z.1 one_ne_zero | exact absurd z.2 one_ne_zero
  have e := add_one_dim (plus l) ne
  rw [←rel_cubic] at e
  rw [h,e] at g
  unfold defect at g
  split_ifs at g ⊢ <;> omega

end
end Br4.LV

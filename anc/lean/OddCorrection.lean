import FreeEnds

/-! The four-terminal sum detects the end reading through D in odd
arity. This yields the second factor of two in the recurrence. -/
namespace Br4.Plane
open Tone Port Subgroup
noncomputable section
variable {I : Type} [DecidableEq I] {x y i j : I} {l w a : List I}
set_option maxHeartbeats 1100000

lemma Fresh.reverse_case (h : Fresh x y l) (q : w.Perm l) :
    both (ports l) (term x y (y::w++[x])) = ((w.length+1 : ℕ) : F) ∧
    event (y::w++[x]) (simple x y) = 1 := by
  have g : Fresh y x l := ⟨h.diff.symm,h.right,h.left,h.nd⟩
  have transposed (d e : Port I) (ne : d ≠ e) :
      term x y (y::w++[x]) d e = term y x (y::w++[x]) e d := by
    have k : polar x y (extra d e t p) = switch ∘ polar y x (extra e d t p) := by
      have m : polar x y (extra d e t p) =
          put (actor y) (actor x) t p (extra d e t p) := by
        funext z;simp only [polar,put];split_ifs <;> first | rfl | grind [Fresh]
      exact m.trans (exchange4 _ _ _ _ ne)
    rw [term,k,event_switch];rfl
  have z : simple x y = switch ∘ simple y x := by
    funext r
    simp only [simple,polar,put,Function.comp_apply];split_ifs <;> first | rfl | grind [Fresh]
  constructor
  · refine Eq.trans ?_ (g.at_ends q)
    apply wedge_eq (ports_nd h.nd)
    intro d _ e _ ne
    rw [sym,sym,transposed d e ne,transposed e d ne.symm,add_comm]
  · rw [z,event_switch,g.live q]

lemma Fresh.cuts (h : Fresh x y l) (q : (i::a++[j]).Perm (x::y::l)) :
    both (ports l) (term x y (i::a++[j])) =
      ((l.length+1 : ℕ) : F) * event (i::a++[j]) (simple x y) := by
  have nd := q.nodup_iff.mpr h.full
  have head : i ∉ a++[j] := (List.nodup_cons.mp nd).1
  have last : j ∉ i::a := by
    have u := (List.perm_append_singleton j (i::a)).nodup_iff.mp nd
    exact (List.nodup_cons.mp u).1
  by_cases first : i ∈ l
  · rw [List.cons_append,h.fail_first first,mul_zero]
    exact h.cancel_free (head_twins i _ head) (by simp [ports]) (by simp [ports,first]) (by simp)
  by_cases final : j ∈ l
  · rw [h.fail_last final,mul_zero]
    exact h.cancel_free (tail_twins j _ last) (by simp [ports]) (by simp [ports,final]) (by simp)
  have r : i=x ∨ i=y := by simpa [first] using q.mem_iff.mp (show i ∈ i::a++[j] by simp)
  have s : j=x ∨ j=y := by simpa [final] using q.mem_iff.mp (show j ∈ i::a++[j] by simp)
  rcases r with rfl|rfl <;> rcases s with rfl|rfl
  · exact (last List.mem_cons_self).elim
  · have m := (((List.perm_append_singleton j a).cons i).symm.trans q).cons_inv.cons_inv
    rw [h.at_ends m,h.live m,m.length_eq,mul_one]
  · have m := ((((List.perm_append_singleton j a).cons i).symm.trans q).trans
      (List.Perm.swap _ _ _)).cons_inv.cons_inv
    rw [(h.reverse_case m).1,(h.reverse_case m).2,m.length_eq,mul_one]
  · exact (last List.mem_cons_self).elim

lemma Fresh.factor_col (h : Fresh x y l) (even : l.length % 2 = 0)
    (q : w.Perm (x::y::l)) : h.psi (h.D (column _ w)) = h.ends (column _ w) := by
  have len := q.length_eq
  have c : ((l.length+1 : ℕ) : F) = 1 := by
    have a : l.length=2*(l.length/2) := by omega
    rw [a,Nat.cast_add,Nat.cast_mul,Nat.cast_one,show ((2:ℕ) : F)=0 by decide,zero_mul,zero_add]
  rw [h.psi_col,h.ends_col]
  cases w with
  | nil => simp at len
  | cons i w =>
    induction w using List.reverseRecOn with
    | nil => simp at len
    | append_singleton a j _ =>
      have t := h.cuts (a:=a) (i:=i) (j:=j) q
      rw [c,one_mul] at t
      exact congrArg Multiplicative.ofAdd t

theorem Fresh.factor (h : Fresh x y l) (even : l.length % 2 = 0) {v : Vector (x::y::l)}
    (m : v ∈ span (x::y::l)) : h.psi (h.D v) = h.ends v := by
  have z : span (x::y::l) ≤ ((h.psi.comp h.D) * h.ends⁻¹).ker := by
    apply span_le
    intro w q
    rw [MonoidHom.mem_ker,MonoidHom.mul_apply,MonoidHom.comp_apply,MonoidHom.inv_apply,
      h.factor_col even q,mul_inv_cancel]
  exact mul_inv_eq_one.mp (MonoidHom.mem_ker.mp (z m))

theorem Fresh.strict (h : Fresh x y l) (even : l.length % 2 = 0) :
    h.inside.map h.D < (span (x::y::l)).map h.D := by
  refine lt_of_le_not_ge (map_mono h.proper.le) ?_
  intro sub
  apply h.proper.not_ge
  intro v hv
  obtain ⟨u,hu,eq⟩ := sub (show h.D v ∈ (span (x::y::l)).map h.D from ⟨v,hv,rfl⟩)
  refine ⟨MonoidHom.mem_ker.mpr ?_,hv⟩
  rw [←h.factor even hv,←eq,h.factor even (h.proper.le hu)]
  exact MonoidHom.mem_ker.mp hu.1

theorem Fresh.two_more (h : Fresh x y l) (big : 2 ≤ l.length) (even : l.length % 2 = 0) :
    Nat.card (span l) * Nat.card (span (x::l)) * Nat.card (span (x::l)) * 2 * 2 ≤
      Nat.card (span (x::y::l)) := by
  haveI := finite_im (span (x::y::l)) h.D
  apply h.refined big
  apply proper_double
  exact h.strict even

end
end Br4.Plane

import PairQuotient

/-! Reversal exchanges the two outside terminals, both for the
cubic quotient and for its path readings. -/
namespace Br4.LV
open Plane Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {l w : List I} {u : V I}
set_option maxHeartbeats 1000000

omit [DecidableEq I] in
@[simp] lemma rev_rev (v : V I) : rev (rev v) = v := by
  induction v using all_ind with
  | z => simp
  | a _ _ h k => rw [map_add,map_add,h,k]
  | m w => simp

omit [DecidableEq I] in
lemma rev_inc (w : List I) : rev (inc w) = inc w.reverse := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [inc_cons,map_add,map_add,rev_mul,ih,rev_wt,List.reverse_singleton,List.reverse_cons,inc_app,inc_one]

lemma rev_select (l : List I) (u : V I) : rev (select l u) = select l (rev u) := by
  induction u using all_ind with
  | z => simp
  | a _ _ h k => simp only [map_add,h,k]
  | m w =>
    have e : w.reverse.Perm l ↔ w.Perm l :=
      ⟨fun p => (List.reverse_perm w).symm.trans p,fun p => (List.reverse_perm w).trans p⟩
    rw [select_wt,rev_wt,select_wt]
    simp only [e,apply_ite rev,rev_wt,map_zero]

lemma rev_cubic (w : List I) : rev (cubic w) = cubic w.reverse := by
  rw [←select_cube,←select_cube,rev_select,rev_mul,rev_mul,rev_inc,←LV.mul_assoc,
    select_perm (List.reverse_perm _)]

omit [DecidableEq I] in
lemma rev_frame (s t : List I) (v : V I) : rev (frame s t v) = frame t.reverse s.reverse (rev v) := by
  rw [frame_eq,rev_mul,rev_mul,rev_wt,rev_wt,←LV.mul_assoc,←frame_eq]

lemma rev_row (s w t : List I) : rev (row s w t) = row t.reverse w.reverse s.reverse := by
  rw [row,rev_frame,rev_cubic,row]

omit [DecidableEq I] in
lemma rev_order {s t : List I} (q : (s++w++t).Perm l) :
    (t.reverse++w.reverse++s.reverse).Perm l := by
  simpa using (List.reverse_perm _).trans q

lemma rev_rel (m : u ∈ rel l) : rev u ∈ rel l := by
  suffices h : rel l ≤ (rel l).comap rev from h m
  apply rel_le
  intro s w t q
  rw [mem_comap,rev_row];exact row_mem (rev_order q)

lemma rev_plus (m : u ∈ plus l) : rev u ∈ plus l := by
  suffices h : plus l ≤ (plus l).comap rev from h m
  apply plus_le
  · intro s w t q n
    rw [mem_comap,rev_row]
    exact plus_row (rev_order q) (by simpa [or_comm] using n)
  · intro w p
    rw [mem_comap,map_add,rev_cubic,rev_cubic]
    exact diff_mem' ((List.reverse_perm _).trans p) (List.reverse_perm l)

lemma comb_rev (a b : Tone) (w : Plane.W) : comb a b w.reverse = comb b a w := by
  induction w generalizing a b with
  | nil => cases a <;> cases b <;> rfl
  | cons i w ih => rw [List.reverse_cons,comb_append,ih];rfl

def reverseProbe (P : Probe I) : Probe I := {P with input := P.output, output := P.input}

omit [DecidableEq I] in
theorem rev_Q (m : u ∈ Q l) : rev u ∈ Q l := by
  rw [mem_Q] at m ⊢
  refine ⟨rev_mem m.1,?_⟩
  intro P g
  have k : (reverseProbe P).valid l := g.perm (.swap _ _ _)
  refine Eq.trans ?_ (m.2 _ k)
  refine eq_on m.1 (f:=(listen P).comp rev) ?_
  intro w _
  rw [LinearMap.comp_apply,rev_wt,listen_wt,listen_wt]
  simp only [Plane.measure,List.map_reverse,comb_rev,reverseProbe]

end
end Br4.LV

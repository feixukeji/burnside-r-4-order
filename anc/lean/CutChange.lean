import ComparisonContext

/-! Comparisons with the last priorities omitted. The extra edge
created by an interior duplication contributes the outer comparison. -/
namespace Br4.Compare
open LV
noncomputable section
variable {I : Type} [DecidableEq I] {o s r w : List I} {x y a b c d : I}
set_option maxHeartbeats 1000000

omit [DecidableEq I] in
lemma edges_split (s t : List I) (x : I) :
    edges (s++x::t)=edges (s++[x]) ++ edges (x::t) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    cases s with
    | nil => rfl
    | cons k l => rw [List.cons_append,List.cons_append,List.cons_append,List.cons_append,
        edges_cons,edges_cons,List.cons_append];exact congrArg _ ih

lemma cuts_split (o s t : List I) (a d x : I) :
    cuts o a d (s++x::t)=cuts o a d (s++[x])+cuts o a d (x::t) := by
  rw [cuts,cuts,cuts,edges_split,List.map_append,List.sum_append]

lemma cuts_front (o : List I) (a d x y : I) (w : List I) :
    cuts o a d (x::y::w)=win [a,x] [y,d] o + cuts o a d (y::w) := rfl

lemma cuts_back (o : List I) (a d x y : I) (w : List I) :
    cuts o a d (w++[x,y])=cuts o a d (w++[x])+win [a,x] [y,d] o := by
  rw [cuts_split o w [y] a d x,cuts_front]
  change _ + (_ + 0) = _
  rw [add_zero]

omit [DecidableEq I] in
lemma win_miss (x0 : x ∉ o) (y0 : y ∉ o) : ∀ i ∈ o, i≠x ∧ i≠y :=
  fun _ k => ⟨fun e => x0 (e ▸ k),fun e => y0 (e ▸ k)⟩

lemma only_left {u v : List I} (h : ∃ i ∈ o, i∈u) (k : ∀ i ∈ o, i ∉ v) :
    win u v o=1 := by
  obtain ⟨i,hi,g⟩ := h
  induction o with
  | nil => simp at hi
  | cons j t ih =>
    rw [win]
    split
    · rfl
    rename_i e
    have ne : i≠j := by rintro rfl;contradiction
    rw [if_neg (k j List.mem_cons_self)]
    exact ih (fun _ m => k _ (List.mem_cons_of_mem _ m)) ((List.mem_cons.mp hi).resolve_left ne)

lemma only_right {u v : List I} (h : ∀ i ∈ o, i∉u) (k : ∃ i ∈ o, i∈v) :
    win u v o=0 := by
  obtain ⟨i,hi,g⟩ := k
  induction o with
  | nil => simp at hi
  | cons j t ih =>
    rw [win,if_neg (h _ List.mem_cons_self)]
    split
    · rfl
    rename_i e
    have ne : i≠j := by rintro rfl;contradiction
    exact ih (fun _ m => h _ (List.mem_cons_of_mem _ m)) ((List.mem_cons.mp hi).resolve_left ne)

lemma change_right (x0 : x∉o) (y0 : y∉o) (a : I) (w : List I) :
    cuts o a y w = cuts o a x w := by
  apply congrArg List.sum;apply List.map_congr_left
  intro p _
  apply win_congr
  intro i hi
  have k := win_miss x0 y0 i hi
  simp [k.1,k.2]

lemma change_head (x0 : x∉o) (y0 : y∉o) (w : List I) (a d : I) :
    cuts o a d (y::w)=cuts o a d (x::w) := by
  cases w with
  | nil => rfl
  | cons b w =>
    rw [cuts_front,cuts_front]
    apply congrArg (·+_)
    apply win_congr
    intro i hi
    have k := win_miss x0 y0 i hi
    simp [k.1,k.2]

lemma change_middle (x0 : x∉o) (y0 : y∉o) (s w : List I) (a d : I) :
    cuts o a d (s++x::y::w) = cuts o a d (s++x::w) + win [a] [d] o := by
  have eq : win [a,x] [y,d] o = win [a] [d] o := by
    apply win_congr
    intro i hi;have k := win_miss x0 y0 i hi
    simp [k.1,k.2]
  rw [cuts_split,cuts_front,cuts_split o s w,eq,change_head x0 y0,_root_.add_assoc,
    add_comm (win _ _ _)]

lemma ignoreB (m : ∃ i ∈ o, i=a ∨ i=d) (t w : List I) :
    compB (o++t) (a::w++[d])=compB o (a::w++[d]) := by
  rw [B_eq,B_eq];exact win_found (by simpa using m)

lemma ignoreL (a d : I) (w t : List I)
    (m : ∀ i j, (i,j) ∈ edges w → ∃ k ∈ o, k=a ∨ k=i ∨ k=j ∨ k=d) :
    compL (o++t) (a::w++[d])=compL o (a::w++[d]) := by
  rw [L_eq,L_eq,cuts,cuts]
  apply congrArg List.sum; apply List.map_congr_left
  rintro ⟨i,j⟩ h
  apply win_found
  simpa only [List.mem_cons,List.not_mem_nil,or_false,or_assoc] using m i j h

end
end Br4.Compare

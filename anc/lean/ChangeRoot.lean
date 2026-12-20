import AnyRoot

/-! Evaluation on arbitrary multilinear lists by induction on the
part preceding mark zero. -/
namespace Br4.NextMark
open Burnside Subgroup Finset Lists Plane
noncomputable section
variable {i : ℕ} {s l t : Word i} {a b : Mark i}
set_option maxHeartbeats 1500000

lemma step_group (hi : 4 ≤ i) (P : Chart i)
    (g : (s++a::l++(b::t)).Perm (Cubic.letters i))
    (k : (s++[b]++a::l++t).Perm (Cubic.letters i)) :
    result hi P (termG s a (l++[b]) t) =
    result hi P (termG s a l (b::t)) + result hi P (termG (s++[b]) a l t) := by
  refine combine hi P (term_weight g) (term_weight k) ?_
  have e := g.length_eq.trans (Cubic.len _)
  simp only [List.length_append,List.length_cons] at e
  have j := Marks.jacobi_tail (law (i+1)) (Marks.act_weight x s (all_zero (x 0)))
    (Marks.act_weight x l (all_zero (x a))) (all_zero (x b)) x t
  rw [show 0+s.length+(0+l.length)+0+3+t.length=i+1 by omega] at j
  rw [action_eq,j]
  simp only [termG,Marks.act,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem right_read (hi : 4 ≤ i) (P : Chart i)
    (q : (s++a::l++t).Perm (Cubic.letters i)) :
    result hi P (termG s a l t) = total P.val.vars (termC P s a l t) := by
  induction l using List.reverseRecOn generalizing s t with
  | nil =>
    have p : (s++a::t).Perm (Cubic.letters i) := by simpa using q
    refine Eq.trans ?_ ((at_base hi P p).trans ?_)
    · simp [termG,Marks.act,List.foldl_append]
    · apply sum_congr rfl
      intro c _
      simp [combValue,termC,Plane.comb,state,List.foldl_append]
  | append_singleton l b ih =>
    have g : (s++a::l++(b::t)).Perm (Cubic.letters i) := by simpa using q
    have k : (s++[b]++a::l++t).Perm (Cubic.letters i) := by
      have z := (List.perm_middle (l₁:=a::l) (l₂:=t) (a:=b)).symm.append_left s
      simpa using z.trans (show (s ++ ((a::l)++b::t)).Perm (Cubic.letters i) by simpa using g)
    rw [step_group hi P g k,ih g,ih k,←total_add]
    exact sum_congr rfl fun _ _ => (step_color _ _ _ _ _ _ _).symm

lemma result_eq (hi : 4 ≤ i) (P : Chart i) {u v : B (i+1)}
    (hu : u ∈ L (B (i+1)) i) (hv : v ∈ L (B (i+1)) i)
    (e : q (i+1) u = q (i+1) v) : result hi P u = result hi P v := by
  have t : projectLayer _ _ ⟨u,hu⟩ = projectLayer _ _ ⟨v,hv⟩ := Subtype.ext e
  rw [result,result,dif_pos hu,dif_pos hv,t]

theorem any_word (hi : 4 ≤ i) (P : Chart i) {w : Word i} (q : w.Perm (List.finRange (i+1))) :
    (Polar.reading hi w P).toAdd = total P.val.vars (fun c => combValue P c w) := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr (List.mem_finRange 0))
  rw [←Cubic.root] at q
  have p := (List.perm_middle.symm.trans q).cons_inv
  have n := q.length_eq.trans (by rw [List.length_cons,Cubic.len])
  rw [←at_word hi P n]
  cases u with
  | nil =>
    simpa only [evalList,List.nil_append,List.foldl_map,Marks.act] using at_base hi P p
  | cons a l =>
    have e := p.length_eq.trans (Cubic.len i)
    rw [List.length_append,List.length_cons] at e
    have h := Marks.act_congr x v (Lists.swap_at (law (i+1)) (all_zero (x (0:Mark i)))
      (Marks.act_weight x l (all_zero (x a))))
    rw [show 0+(0+l.length)+2+v.length=i+1 by omega] at h
    refine Eq.trans (result_eq hi P (Probes.eval_mem n)
      (term_weight (s:=[]) (a:=a) (l:=l) (t:=v) p) ?_) ?_
    · simpa only [termG,List.cons_append,evalList,List.map_append,List.foldl_append,
        List.map_cons,List.foldl_cons,List.foldl_map,Marks.act,List.foldl_nil] using h
    rw [right_read hi P (s:=[]) (a:=a) (l:=l) (t:=v) p]
    apply sum_congr rfl
    intro c _
    simp only [termC,combValue,List.cons_append,state,List.map_append,List.map_cons,Plane.comb,
      List.foldl_append,List.foldl_cons,List.map_nil,List.foldl_nil]
    rw [Plane.comm]

end
end Br4.NextMark

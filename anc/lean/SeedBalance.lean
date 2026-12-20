import SeedResponse
import SeedPolynomial

/-! Cancel the first component by an even number of full cubics. On
each nonspecial doubled actor the two orders agree after projection
and the end coefficient is one. -/
namespace Br4.Cyclic
open Burnside LV Face.Root
noncomputable section
variable {r : ℕ} [NeZero r] {l w : W r} {i b k : Fin r}
set_option maxHeartbeats 1300000

def lead (i b : Fin r) (w : W r) := select (i::b::w) (poly i b w)

def residual (a : List (Cut (i::b::w))) :=
  (keepRow (i::b::w) (lists i b w) ++ a.flatMap Cut.lift).filter
    (fun z => !decide (z.Perm (i::b::w)))

omit [NeZero r] in
lemma total_append (s t : List (W r)) : total (s++t)=total s+total t := by simp [total]

omit [NeZero r] in
lemma balanced_first (len : l.length+1=r) (a : List (Cut l)) :
    select l (total (a.flatMap Cut.lift))=(a.map Cut.first).sum := by
  induction a with
  | nil => simp [total]
  | cons u a ih => rw [List.flatMap_cons,total_append,map_add,first_component len,ih,List.map_cons,List.sum_cons]

omit [NeZero r] in
lemma remove_low (len : (i::b::w).length+1=r) (a : List (Cut (i::b::w)))
    (h : (a.map Cut.first).sum=lead i b w) :
    total (residual a) = total (keepRow (i::b::w) (lists i b w)) + total (a.flatMap Cut.lift) := by
  have q := total_split (i::b::w) (keepRow (i::b::w) (lists i b w) ++ a.flatMap Cut.lift)
  rw [total_append,map_add,select_kept _ len,lists_poly,balanced_first len,h,lead,two,zero_add] at q
  exact q.symm

omit [NeZero r] in
lemma residual_shape (nd : (i::b::w).Nodup) (len : (i::b::w).length+1=r)
    (a : List (Cut (i::b::w))) (m : l ∈ residual a) :
    l ⊆ i::b::w ∧ i::b::w ⊆ l ∧ l.length=r := by
  obtain ⟨t,e⟩ := List.mem_filter.mp m
  rcases List.mem_append.mp t with p|p
  · obtain ⟨t,h⟩ := List.mem_filter.mp p
    obtain ⟨g,k⟩ := List.mem_filter.mp t
    have sub : i::b::w ⊆ l := fun j m => by simpa using List.all_eq_true.mp k j m
    have d : ¬l.Perm (i::b::w) := by simpa using e
    have lt := lt_of_not_ge (fun h => d ((nd.subperm sub).perm_of_length_le h).symm)
    exact ⟨lists_support g,sub,by have := of_decide_eq_true h;omega⟩
  have k : l ∈ excess a := List.mem_filter.mpr ⟨p,e⟩
  exact ⟨excess_subset k,excess_support nd len k⟩

lemma residual_resolves (nd : (0::i::b::w).Nodup) (len : (i::b::w).length+1=r)
    (a : List (Cut (i::b::w))) : Resolves (i::b::w) (total (residual a)) := by
  have n := (List.nodup_cons.mp nd).2
  have all (v) (m : v∈residual a) : Resolves (i::b::w) (wt v) := by
    obtain ⟨s,t,k⟩ := residual_shape n len a m
    obtain ⟨j,p⟩ := Eight.repeat_one n t (k.trans len.symm)
    exact resolve_word nd p (s (p.mem_iff.mpr List.mem_cons_self))
  generalize residual a=L at all ⊢
  induction L with
  | nil => exact ⟨fun _ => 0,by simp [total],by simp [total]⟩
  | cons v L ih => exact (all v List.mem_cons_self).add (ih (fun z m => all z (List.mem_cons_of_mem _ m)))

lemma probe_norms (nd : (0::l).Nodup) (len : l.length+1=r) (a : List (Cut l)) (k : Fin r) :
    probe l k (total (a.flatMap Cut.lift)) ∈ rel (0::l) := by
  induction a with
  | nil => simp [total]
  | cons b a ih =>
    rw [List.flatMap_cons,total_append,map_add]
    exact Submodule.add_mem _ (probe_cut nd len b k) ih

lemma probe_lists (nd : (0::l).Nodup) (len : l.length+1=r) (L : List (W r)) (k : Fin r) :
    probe l k (total (keepRow l L)) = probe l k (total L) := by
  rw [keepRow,filter_map_zero _ _ _ (by intro w h;apply probe_long len;simpa using h),
    filter_map_zero _ _ _ (by
      intro w h;apply probe_miss nd;intro g;apply h
      exact List.all_eq_true.mpr (fun a m => by simpa using g m))]

lemma probe_component (nd : (0::i::b::w).Nodup) (len : (i::b::w).length+1=r)
    (a : List (Cut (i::b::w))) (h : (a.map Cut.first).sum=lead i b w) (m : k∈w) :
    probe (i::b::w) k (total (residual a)) ∈ LV.Q (0::i::b::w) := by
  rw [remove_low len a h,map_add,probe_lists nd len,lists_poly]
  have d := (List.nodup_cons.mp nd).2
  simp only [List.nodup_cons,List.mem_cons,not_or] at d
  exact Submodule.add_mem _ (poly_probe nd List.mem_cons_self d.1.1 d.1.2
    (fun z => d.1.2 (z ▸ m)) (fun z => d.2.1 (z ▸ m))) (rel_Q nd (probe_norms nd len a k))

omit [NeZero r] in
lemma end_lists (len : l.length+1=r) (big : 3≤r) (m : k∈l) (L : List (W r)) :
    edge k (l.erase k) (total (keepRow l L))=edge k (l.erase k) (total L) := by
  have size := List.length_erase_of_mem m
  rw [keepRow,total_kept _ _ (by
    intro w h;obtain ⟨z,rfl,p⟩ := edge_hit h
    simp only [decide_eq_true_eq,List.length_cons,List.length_append,List.length_nil,p.length_eq];omega),
    total_kept _ _ (by
      intro w h;obtain ⟨z,rfl,p⟩ := edge_hit h
      apply List.all_eq_true.mpr;intro j hj
      by_cases e : j=k
      · simp [e]
      have v := p.mem_iff.mpr ((List.mem_erase_of_ne e).mpr hj)
      simp [v])]

omit [NeZero r] in
lemma end_norms (nd : l.Nodup) (len : l.length+1=r) (big : 3≤r) (m : k∈l) (a : List (Cut l)) :
    edge k (l.erase k) (total (a.flatMap Cut.lift))=(a.map Cut.full).sum := by
  induction a with
  | nil => simp [total]
  | cons b a ih =>
    rw [List.flatMap_cons,total_append,map_add,edge_row nd len big m,ih,List.map_cons,List.sum_cons]

omit [NeZero r] in
lemma end_component (nd : (i::b::w).Nodup) (len : (i::b::w).length+1=r) (big : 5 ≤ r)
    (a : List (Cut (i::b::w))) (h : (a.map Cut.first).sum=lead i b w)
    (z : (a.map Cut.full).sum=0) (m : k∈w) :
    edge k ((i::b::w).erase k) (total (residual a))=1 := by
  have k' : k∈i::b::w := by simp [m]
  rw [remove_low len a h,map_add,end_norms nd len (by omega) k' a,z,add_zero,
    end_lists len (by omega) k',lists_poly,edge_mixed nd m (by simp only [List.length_cons] at len;omega)]

end
end Br4.Cyclic

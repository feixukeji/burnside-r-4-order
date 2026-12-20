import SeedLetter
import Repetition

/-! Resolve the leading relation into the distinguished folded lines.
All the equations up to this point are in the formal list vector spaces. -/
namespace Br4.Face.Root
open LV Finset
noncomputable section
variable {r : ℕ} [NeZero r] {l w : W r} {i j : Fin r}
set_option maxHeartbeats 1400000

def Resolves (l : W r) (v : V (Fin r)) :=
  ∃ f : Fin r → V (Fin r),
    (∑ j ∈ l.toFinset, rename (fuse j) (f j))=v ∧
    ∀ i∈l, f i ∈ words (0::l) ∧
      probe l i v=diff 0 i (f i) ∧ edge i (l.erase i) v=ends 0 i (f i)

lemma other (nd : (0::l).Nodup) (h : w.Perm (j::l)) (m : j∈l) (ne : i ≠ j) :
    probe l i (wt w)=0 ∧ edge i (l.erase i) (wt w)=0 := by
  have two : 1 < w.count j := by
    rw [h.count_eq,List.count_cons_self,List.count_eq_one_of_mem (List.nodup_cons.mp nd).2 m];decide
  constructor
  · rw [probe_wt]
    exact omit_repeat nd (mon_repeat _ (show splitAt i j=[j] from if_neg ne.symm) two)
  by_contra k
  obtain ⟨u,rfl,_⟩ := edge_hit k
  have c := h.count_eq i
  have bound := List.nodup_iff_count_le_one.mp (List.nodup_cons.mp nd).2 i
  rw [List.count_cons_self,List.count_append,List.count_cons_self,List.count_nil,List.count_cons] at c
  simp [ne.symm] at c;omega

lemma resolve_word (nd : (0::l).Nodup) (h : w.Perm (j::l)) (m : j∈l) :
    Resolves l (wt w) := by
  have two : 2 ≤ w.count j := by
    rw [h.count_eq,List.count_cons_self,List.count_eq_one_of_mem (List.nodup_cons.mp nd).2 m]
  obtain ⟨s,t,u,rfl⟩ := Forms.extract_two j w two
  let b := s++0::(t++j::u)
  have p : b.Perm (0::l) := lifted_order h
  refine ⟨fun i => if i=j then wt b else 0,?_,?_⟩
  · rw [sum_eq_single_of_mem j (List.mem_toFinset.mpr m) (by
      intro i _ ne;simp [ne])]
    simp only [if_true,rename_wt,b,fuse_at (p.nodup_iff.mpr nd)]
  intro i _
  dsimp only
  split
  · rename_i k;subst i
    exact ⟨LV.atom p,probe_at nd h,edge_read nd h⟩
  rename_i k
  rw [map_zero,map_zero]
  exact ⟨Submodule.zero_mem _,other nd h m k⟩

lemma Resolves.add {v u : V (Fin r)} (a : Resolves l v) (b : Resolves l u) :
    Resolves l (v+u) := by
  obtain ⟨f,rfl,h⟩ := a
  obtain ⟨g,rfl,k⟩ := b
  refine ⟨fun i => f i + g i,by simp only [map_add,sum_add_distrib],?_⟩
  intro i m
  obtain ⟨a,e,d⟩ := h i m
  obtain ⟨b,s,t⟩ := k i m
  exact ⟨Submodule.add_mem _ a b,by rw [map_add,e,s,map_add],by rw [map_add,d,t,map_add]⟩

omit [NeZero r] in
lemma excess_subset {a : List (Cut l)} (h : w ∈ excess a) : w ⊆ l := by
  obtain ⟨b,_,k⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_filter.mp k).1).1
  intro i hit
  apply b.order.mem_iff.mp
  simp only [List.mem_append] at hit ⊢
  exact hit.imp_left (fun h => h.imp_right (fun p => Marks.allocated_subset m p))

theorem resolve_excess (nd : (0::l).Nodup) (len : l.length+1=r) (a : List (Cut l)) :
    Resolves l (total (excess a)) := by
  have all (w) (m : w ∈ excess a) : Resolves l (wt w) := by
    have n := (List.nodup_cons.mp nd).2
    obtain ⟨sub,h⟩ := excess_support n len m
    obtain ⟨j,p⟩ := Eight.repeat_one n sub (h.trans len.symm)
    exact resolve_word nd p (excess_subset m (p.mem_iff.mpr List.mem_cons_self))
  generalize excess a = L at all ⊢
  induction L with
  | nil => exact ⟨fun _ => 0,by simp [total],by simp [total]⟩
  | cons w L ih => exact (all w List.mem_cons_self).add (ih (fun z m => all z (List.mem_cons_of_mem _ m)))

theorem resolved (nd : (0::l).Nodup) (len : l.length+1=r) (big : 3 ≤ r)
    (a : List (Cut l)) (full : (a.map Cut.full).sum=1) (zero : (a.map Cut.first).sum=0) :
    ∃ f : Fin r → V (Fin r),
      (∑ i ∈ l.toFinset, rename (fuse i) (f i))=total (excess a) ∧
      ∀ i∈l, f i∈words (0::l) ∧ diff 0 i (f i) ∈ LV.Q (0::l) ∧ ends 0 i (f i)=1 := by
  obtain ⟨f,g,h⟩ := resolve_excess nd len a
  refine ⟨f,g,fun i m => ?_⟩
  obtain ⟨b,p,k⟩ := h i m
  rw [excess_end (List.nodup_cons.mp nd).2 len big m,full] at k
  exact ⟨b,by rw [←p];exact rel_Q nd (probe_excess nd len a zero i),k.symm⟩

end
end Br4.Face.Root

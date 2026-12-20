import ModifiedSlide

namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l w : List I} {u : V I}
set_option maxHeartbeats 900000

lemma expand_old (x y : I) (w : List I) : w ⊆ expand x y w := by
  intro z hz
  rw [expand,List.mem_flatMap]
  refine ⟨z,hz,?_⟩
  unfold block;split <;> simp [*]

lemma Insertion.expanded (h : Insertion x y l) :
    (expand x y w).Perm (y::l) ↔ w.Perm l := by
  refine ⟨?_,h.target⟩
  intro p
  have m : x∈w := by
    by_contra n
    have q := p.mem_iff.mpr (List.mem_cons_of_mem _ h.old)
    rw [expand_id _ n] at q
    contradiction
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp m
  rw [expand_append,expand_cons] at p
  have nd := p.nodup_iff.mpr h.pair.nd
  obtain ⟨a,b⟩ := pair_apart nd
  have k : x ∉ s := fun g => (a x (expand_old _ _ _ g)).1 rfl
  have g : x ∉ t := fun g => (b x (expand_old _ _ _ g)).1 rfl
  rw [expand_id _ k,expand_id _ g] at p
  have z : ((s++[x])++y::t).Perm (y::l) := by simpa using p
  simpa using (List.perm_middle.symm.trans z).cons_inv

theorem Insertion.select_j (h : Insertion x y l) (u : V I) :
    j x y (select l u)=select (y::l) (j x y u) := by
  induction u using all_ind with
  | z => simp
  | a _ _ g k => rw [map_add,map_add,map_add,map_add,g,k]
  | m w =>
    rw [select_wt,j_wt,select_wt]
    simp only [h.expanded,apply_ite (j x y),j_wt,map_zero]

lemma j_inc (y : I) (m : x ∉ l) : j x y (inc l) = inc l := by
  refine part_eq (part_inc l) (k:=LinearMap.id) ?_
  intro s g
  rw [j_wt,expand_id y (fun h => m (g h))];rfl

lemma j_mul (x y : I) (u v : V I) : j x y (u⊙v) = j x y u ⊙ j x y v := sub_mul _ _ _

lemma TwoNew.preimage (h : TwoNew x y l) {u : V I} (m : u ∈ words (x::l))
    (k : diff x y (j x y u) ∈ rel (x::y::l)) : u ∈ Q (x::l) := by
  have p : (y::x::l).Perm (x::y::l) := List.Perm.swap _ _ _
  exact (split_kernel h.insert m).mp ((rel_perm p).ge k)

lemma TwoNew.map_bS (h : TwoNew x y l) (m : u ∈ rel (x::l)) :
    j x y u ∈ baseS x y (x::y::l) :=
  (baseS_perm _ _ (List.Perm.swap _ _ _)).le (h.insert.join_rel m)

end
end Br4.LV

import TripleSplit

/-! A triple split on a disjoint set of indices preserves the relations used to remove an earlier pair. -/
namespace Br4.LV
open Submodule Triples
noncomputable section
variable {I : Type} [DecidableEq I] {l w s t : List I} {x y z : I} {v : V I}
set_option maxHeartbeats 1100000

variable {a b c : I}

omit [DecidableEq I] in
lemma TwoNew.later (h : TwoNew x y l) (m : Pair a b l) :
    Pair a b (x::y::l) := ⟨h.clean,by simp [m.left],by simp [m.right],m.ne⟩

omit [DecidableEq I] in
lemma pair_enlarge (h : Insertion a b l) (p : Pair x y l) :
    Pair x y (b::l) := ⟨h.pair.nd,by simp [p.left],by simp [p.right],p.ne⟩

lemma Pair.floor_Q (p : Pair x y l) : Q l ≤ floorJ x y l :=
  (invisible_J p).trans (sup_le_sup_right (plus_rel _) _)

lemma Remote.swap_J (r : Remote x y a b) (p : Pair a b l) (m : v ∈ floorJ x y l) :
    tau a b v ∈ floorJ x y l := by
  have g : floorJ x y l ≤ (floorJ x y l).comap (tau a b) := by
    refine sup_le ?_ (sup_le ?_ (adj_le ?_))
    · intro u h
      rw [mem_comap]
      refine mem_sup_left ?_
      have k := rename_rel p.nd (p.perm.nodup_iff.mpr p.nd) h
      exact (rel_perm p.perm).le k
    · rintro _ ⟨v,mv,rfl⟩
      rw [mem_comap,diff_eq,map_add,tau_far r,←diff_eq]
      exact mem_sup_right (mem_sup_left (S_mem _ _ (p.tau_mem mv)))
    · intro s t q
      have b := p.reorder q
      rw [mem_comap,tau_wt]
      simp only [List.map_append,List.map_cons,Equiv.swap_apply_of_ne_of_ne r.xa r.xb,
        Equiv.swap_apply_of_ne_of_ne r.ya r.yb] at b ⊢
      refine mem_sup_right (mem_sup_right ?_)
      exact subset_span ⟨_,_,b,rfl⟩
  exact g m

lemma Remote.split_J (r : Remote x y a b) (p : Pair x y l) (h : Insertion a b l)
    (m : v ∈ floorJ x y l) : phi a b v ∈ floorJ x y (b::l) := by
  obtain ⟨u,g,w,k,rfl⟩ := mem_sup.mp m
  rw [map_add]
  refine add_mem ((pair_enlarge h p).floor_Q (h.split_Q (rel_Q p.nd g))) ?_
  rw [phi,LinearMap.comp_apply,diff_eq]
  have z : j a b w ∈ floorJ x y (b::l) := by
    apply mem_sup_right
    obtain ⟨u,s,v,t,rfl⟩ := mem_sup.mp k
    rw [map_add]
    exact add_mem (mem_sup_left (r.transpose.insert_S h s))
      (mem_sup_right (r.transpose.insert_adj h t))
  exact add_mem z (r.swap_J h.pair z)

lemma fan_J (g : Triangle a b c l) (r : Remote x y a c) (t : Remote x y b c)
    (m : v ∈ floorJ x y l) : fan a b c v ∈ floorJ x y l := by
  rw [fan_eq]
  exact add_mem (add_mem m (t.swap_J g.last m)) (r.swap_J (TriplesSide g) m)

lemma Third.far_J (h : Third a b c l) (p : Pair x y l) (r : Remote x y a b)
    (t : Remote x y a c) (m : v ∈ floorJ x y l) :
    complete a b c v ∈ floorJ x y (b::l) := by
  rw [h.split_all]
  exact fan_J h.tri t ⟨r.xb,t.xb,r.yb,t.yb⟩ (r.split_J p h.ins m)

end
end Br4.LV

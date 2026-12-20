import CancelPair

/-! The remaining interchanges commute with insertion at the first actor. For an adjacency move the insertion to a different actor. -/
namespace Br4.LV
open Submodule Module
noncomputable section
variable {I C : Type} [DecidableEq I] [AddCommGroup C] [Module F C]
variable {x y z a b' : I} {l w s t : List I} {v : V I} {g : V I →ₗ[F] C}
set_option maxHeartbeats 1100000

lemma remote_front (h : Remote x y a b') (v : V I) :
    front x y (diff a b' v)=diff a b' (front x y v) := by
  induction v using all_ind with
  | z => simp
  | a _ _ s t => rw [map_add,map_add,map_add,map_add,s,t]
  | m w =>
    cases w with
    | nil => simp [diff_wt,front]
    | cons r w =>
      rw [diff_wt,map_add,front_wt,List.map_cons,front_wt,diff_wt,List.map_cons,
        List.map_cons,List.map_cons,Equiv.swap_apply_of_ne_of_ne h.xa h.xb,
        Equiv.swap_apply_of_ne_of_ne h.ya h.yb]

lemma Cancel.short_S (c : Cancel x y (x::y::l) g) (d : Cancel a b' (x::y::l) g)
    (p : Pair a b' l) :
    LV.S a b' l ≤ LinearMap.ker (g.comp (front x y)) := by
  have h : TwoNew x y l := ⟨c.pair.nd⟩
  have r : Remote x y a b' :=
    ⟨(h.apart a p.left).1.symm,(h.apart b' p.right).1.symm,
     (h.apart a p.left).2.symm,(h.apart b' p.right).2.symm⟩
  rintro _ ⟨v,m,rfl⟩
  rw [LinearMap.mem_ker,LinearMap.comp_apply,remote_front r]
  exact d.S (S_mem _ _ (front_mem x y (List.ne_nil_of_mem p.left) m))

lemma Cancel.short_adj (c : Cancel x y (x::y::l) g) (d : Cancel a b' (x::y::l) g)
    (len : 3≤l.length) :
    LV.adj a b' l ≤ LinearMap.ker (g.comp (front x y)) := by
  have h : TwoNew x y l := ⟨c.pair.nd⟩
  apply adj_le
  intro s t q
  have ne : s++t≠[] := by
    have e := q.length_eq
    intro k;simp at k e; rw [k.1,k.2] at e;simp at e;omega
  obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil _ ne
  have p : (a::b'::(s++t)).Perm l :=
    (Plane.insert_pair a b' (List.Perm.refl (s++t))).symm.trans q
  have pair : TwoNew a b' (s++t) := ⟨p.nodup_iff.mpr h.nd⟩
  have mz : z∈l := p.mem_iff.mp (by simp [m])
  have a₁ := (pair.apart z m).1.symm
  have b₁ := (pair.apart z m).2.symm
  have r := sep_perm h.nd mz x y q
  rw [LinearMap.mem_ker,LinearMap.comp_apply,←compare_mod (h.move_mod mz (atom q)) c.trivial,sep_wt]
  simp only [List.flatMap_append,List.flatMap_cons,around,a₁,b₁,if_false,List.singleton_append] at r ⊢
  apply LinearMap.mem_ker.mp
  apply d.adj
  exact subset_span ⟨_,_,r,rfl⟩

theorem Cancel.short (c : Cancel x y (x::y::l) g) (d : Cancel a b' (x::y::l) g)
    (p : Pair a b' l) (len : 3≤l.length) : Cancel a b' l (g.comp (front x y)) :=
  ⟨p,sup_le (fun _ m => c.shrink (List.ne_nil_of_mem p.left) (rel_Q p.nd m))
    (sup_le (c.short_S d p) (c.short_adj d len))⟩

end
end Br4.LV

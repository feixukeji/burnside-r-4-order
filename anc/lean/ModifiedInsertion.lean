import BlockSub

/-! The three-term insertion U of Lemma 9. Its interchange
difference vanishes by the six-term relation. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y z : I} {l s t : List I} {u v : V I}
set_option maxHeartbeats 1150000

def baseS (x y : I) (l : List I) := rel l ⊔ S x y l

lemma baseS_perm (x y : I) (q : s.Perm l) : baseS x y s=baseS x y l :=
  by rw [baseS,baseS,rel_perm q,S_perm _ _ q]

lemma TwoNew.modified_adj (h : TwoNew x y l) (mz : z ∈ l) (m : u ∈ words l) :
    modify x y z u + sep x y z u ∈ adj x y (x::y::l) := by
  apply congr₀ m
  intro w q
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr mz)
  obtain ⟨a,b⟩ := lone (q.nodup_iff.mpr h.nd)
  have p := sep_order x y q
  have g := ((List.Perm.cons x (.swap _ _ _)).append_left s).trans p
  have k : (s++[z]++x::y::t).Perm (x::y::l) := by
    simpa using ((List.Perm.swap x z (y::t)).append_left s).trans p
  rw [mod_at x y a b,sep_wt,sep_at _ _ a b,add_comm _ (wt (s++x::z::y::t)),
    ←_root_.add_assoc,←_root_.add_assoc,two,zero_add]
  refine add_mem (subset_span ⟨s,z::t,g,rfl⟩) (subset_span ⟨s++[z],t,k,?_⟩)
  simp

lemma TwoNew.six (h : TwoNew x y l) (q : (s++z::t).Perm l) :
    diff x y (modify x y z (wt (s++z::t))) = row s [x,y,z] t := by
  obtain ⟨a,b⟩ := lone (q.nodup_iff.mpr h.nd)
  have p := sep_order x y q
  have g := ((List.Perm.cons x (.swap _ _ _)).append_left s).trans p
  have k : (s++[z]++x::y::t).Perm (x::y::l) := by
    simpa using ((List.Perm.swap x z (y::t)).append_left s).trans p
  have n := nodup_inner (s:=s) (w:=[x,y,z]) (t:=t)
    (by simpa using g.nodup_iff.mpr h.clean)
  rw [mod_at x y a b,map_add,map_add,diff_mid (p.nodup_iff.mpr h.clean),
    diff_adj (g.nodup_iff.mpr h.clean),show s++z::x::y::t=s++[z]++x::y::t by simp,
    diff_adj (k.nodup_iff.mpr h.clean),row_three _ _ n]
  simp only [List.append_assoc,List.singleton_append]
  rw [add_comm (wt _ + wt _) (wt _ + wt _)]

lemma TwoNew.modified_zero (h : TwoNew x y l) (mz : z∈l) (m : u ∈ words l) :
    diff x y (modify x y z u) ∈ rel (x::y::l) := by
  apply maps_to (g:=(diff x y).comp (modify x y z)) m
  intro w q
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr mz)
  rw [LinearMap.comp_apply,h.six q]
  apply row_mem
  simpa using ((List.Perm.cons x (.swap z y t)).append_left s).trans (sep_order x y q)

lemma TwoNew.mod_plus (h : TwoNew x y l) (mz : z∈l) (big : 2≤l.length) (m : u ∈ words l) :
    diff x y (modify x y z u) ∈ plus (x::y::l) := by
  apply maps_to (g:=(diff x y).comp (modify x y z)) m
  intro w q
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr mz)
  rw [LinearMap.comp_apply,h.six q]
  apply plus_row
  · simpa using ((List.Perm.cons x (.swap z y t)).append_left s).trans (sep_order x y q)
  · by_contra! k
    have a := q.length_eq
    simp [k.1,k.2] at a;omega

lemma TwoNew.modified_J (h : TwoNew x y l) (mz : z ∈ l) (m : u ∈ rel l) :
    modify x y z u ∈ floorJ x y (x::y::l) := by
  have k := h.modified_adj mz (rel_words _ m)
  exact (aff_eq (le_trans le_sup_right le_sup_right) k).mpr (h.insert_relation mz m)

end
end Br4.LV

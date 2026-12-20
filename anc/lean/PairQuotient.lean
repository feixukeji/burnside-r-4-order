import TraceAdj

/-! Passage from K to the two-letter-shorter quotient. For the
induction, it is enough to know on the shorter support that the
common kernel consists of cyclic differences modulo ordinary
relations and is killed by the two outer splits. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y z : I} {l w s t : List I} {u : V I}
set_option maxHeartbeats 1050000

lemma K_perm (x y : I) (p : w.Perm l) : K x y w = K x y l := by
  have g {w l : List I} (q : w.Perm l) : separated x y w ≤ separated x y l :=
    sep_le (fun a b c k => subset_span ⟨_,_,_,k.trans q,rfl⟩)
  rw [K,K,J_perm _ _ p,le_antisymm (g p) (g p.symm)]

lemma floorJ_perm (x y : I) (p : w.Perm l) : floorJ x y w = floorJ x y l := by
  rw [floorJ,floorJ,J_perm _ _ p,rel_perm p]

lemma Pair.plus_J (p : Pair x y l) : plus l ⊔ J x y l = floorJ x y l :=
  le_antisymm (sup_le_sup_right (plus_rel _) _) (sup_le p.rel_J le_sup_right)

lemma TwoNew.sep_K (h : TwoNew x y l) (mz : z ∈ l) (m : u ∈ words l) :
    sep x y z u ∈ K x y (x::y::l) := by
  apply maps_to m
  intro w q
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr mz)
  obtain ⟨a,b⟩ := lone (q.nodup_iff.mpr h.nd)
  rw [sep_wt,sep_at _ _ a b]
  exact mem_sup_right (show wt _ ∈ separated x y (x::y::l) from
    subset_span ⟨s,z,t,sep_order x y q,rfl⟩)

lemma TwoNew.representatives (h : TwoNew x y l) :
    K x y (x::y::l) ≤ (words l).map (front x y) ⊔ floorJ x y (x::y::l) := by
  refine sup_le (le_trans le_sup_right le_sup_right) (sep_le ?_)
  intro s z t q
  have z₁ := ((sep_order x y (List.Perm.refl (s++z::t))).symm.trans q).cons_inv.cons_inv
  have mz := z₁.mem_iff.mp (by simp : z ∈ s++z::t)
  obtain ⟨a,b⟩ := lone (z₁.nodup_iff.mpr h.nd)
  have e := h.move_mod mz (atom z₁)
  rw [sep_wt,sep_at _ _ a b] at e
  exact (aff_eq le_sup_right e).mpr (mem_sup_left (mem_map_of_mem (atom z₁)))

lemma TwoNew.decompose_Q (h : TwoNew x y l) (ne : l ≠ []) (m : u ∈ Q (x::y::l)) :
    ∃ v ∈ Q l, u + front x y v ∈ floorJ x y (x::y::l) := by
  have le : plus (x::y::l) ≤ (words l).map (front x y) ⊔ floorJ x y (x::y::l) :=
    (plus_rel _).trans (le_trans le_sup_left le_sup_right)
  obtain ⟨_,⟨v,hv,rfl⟩,a,ha,rfl⟩ := mem_sup.mp ((sup_le le h.representatives)
    (h.pair.invisible_K m))
  have t := (mem_col.mp m).2
  have e := congrArg h.fresh.trace t
  rw [col_add,map_mul,h.trace_front ne hv,h.trace_floor ha,map_one,mul_one] at e
  exact ⟨v,mem_col.mpr ⟨hv,e⟩,by rw [add_right_comm,two,zero_add];exact ha⟩

def Cyclic (l : List I) := Q l ≤ cycles l ⊔ rel l
def DoubleKill (x y : I) (l : List I) := Q l ≤ (rel (x::y::l)).comap (frame [x] [y])

end
end Br4.LV

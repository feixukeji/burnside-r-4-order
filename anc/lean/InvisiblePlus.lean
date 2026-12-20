import DifferenceRead
import SplitPlus

/-! The kernel in the enlarged presentation is fixed by actor swaps.
Modulo S it comes from a shorter invisible vector through j. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l w : List I} {v : V I}
set_option maxHeartbeats 800000

lemma diff_in_split (p : Pair x y l) (_big : 4 ≤ l.length)
    (m : v ∈ plus l ⊔ splitSpace x y l) (h : v ∈ Q l) : v ∈ plus l := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp m
  have g := (Submodule.add_mem_iff_right _ (plus_Q p.nd ha)).mp h
  exact add_mem ha (split_disjoint p hb g)

theorem Pair.plus_fixed (p : Pair x y l) (big : 4 ≤ l.length) (m : v ∈ Q l) :
    diff x y v ∈ plus l :=
  diff_in_split p big (p.delta_zero big (Q_sub _ m) (p.end_zero m)) (p.diff_Q m)

theorem Pair.odd_plus (p : Pair x y l) (big : 4 ≤ l.length) (even : l.length%2=0)
    (m : v ∈ S x y l) (n : v ∈ Q l) : v ∈ plus l := by
  obtain ⟨u,hu,rfl⟩ := m
  exact diff_in_split p big (p.delta_zero big hu (p.odd_diff even hu n)) n

def floorS (x y : I) (l : List I) := plus l ⊔ S x y l

lemma floorS_perm (p : w.Perm l) (x y : I) : floorS x y w = floorS x y l :=
  by rw [floorS,floorS,plus_perm p,S_perm x y p]

theorem Pair.floor_zero (p : Pair x y l) (big : 4 ≤ l.length) (even : l.length%2=0)
    (m : v ∈ floorS x y l) (h : v ∈ Q l) : v ∈ plus l := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp m
  exact add_mem ha (p.odd_plus big even hb ((Submodule.add_mem_iff_right _ (plus_Q p.nd ha)).mp h))

theorem Insertion.cover (h : Insertion x y l) (m : v ∈ Q (y::l)) :
    ∃ u ∈ Q l, v + j x y u ∈ floorS x y (y::l) := by
  have p := h.pair
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp (invisible_J p m)
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_sup.mp hb
  rw [←h.j_range] at ht
  obtain ⟨r,k,rfl⟩ := ht
  have d := p.diff_Q m
  have z : diff x y s=0 := by
    obtain ⟨v,_,rfl⟩ := hs;exact diff_sq _ _ _
  rw [map_add,map_add,z,zero_add] at d
  have u : phi x y r ∈ Q (y::l) :=
    (Submodule.add_mem_iff_right _ (plus_Q p.nd (p.plus_diff ha))).mp d
  refine ⟨r,h.detect k u,?_⟩
  rw [_root_.add_assoc,_root_.add_assoc,two,add_zero]
  exact mem_sup.mpr ⟨_,ha,_,hs,rfl⟩

lemma Insertion.cubic_mod (h : Insertion x y l) (p : w.Perm (y::l)) :
    LV.cubic w + j x y (LV.cubic l) ∈ floorS x y (y::l) := by
  have r := h.target (.refl _)
  have e := (floorS x y (y::l)).add_mem
    (mem_sup_left (diff_mem' p r)) (mem_sup_right (h.cubic (.refl _)))
  rwa [add_comm (j _ _ _),bridge] at e

end
end Br4.LV

import ContractSplit

/-! Two disjoint split images have no common-kernel contribution
in odd arity. The argument accounts for their intersection. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {a b x y : I} {l w : List I} {u v : V I}
set_option maxHeartbeats 1200000

lemma split_S (x y : I) (l : List I) : splitSpace x y l ≤ S x y l :=
  Submodule.map_mono (adj_le (fun _ _ p => atom p))

lemma diff_S (m : v ∈ S x y l) : diff x y v = 0 := by
  obtain ⟨v,h,rfl⟩ := m;exact diff_sq _ _ _

lemma TwoNew.rec_adj (h : TwoNew a b l) (m : v ∈ floorJ a b (a::b::l)) (k : diff a b v ∈ Q (a::b::l)) :
    ∃ u ∈ Q (a::l), v + j a b u ∈ floorS a b (a::b::l) := by
  rw [←h.pair.plus_J] at m
  obtain ⟨r,hr,t,ht,rfl⟩ := mem_sup.mp m
  obtain ⟨s,hs,w,hw,rfl⟩ := mem_sup.mp ht
  have p : (b::a::l).Perm (a::b::l) := .swap _ _ _
  rw [←adj_perm _ _ p,←h.insert.j_range] at hw
  obtain ⟨u,g,rfl⟩ := hw
  rw [map_add,map_add,diff_S hs,zero_add] at k
  have z := (Submodule.add_mem_iff_right _ (plus_Q h.clean (h.pair.plus_diff hr))).mp k
  refine ⟨u,h.insert.detect g ((Q_perm p).ge z),?_⟩
  rw [_root_.add_assoc,_root_.add_assoc,two,add_zero]
  exact mem_sup.mpr ⟨_,hr,_,hs,rfl⟩

lemma TwoNew.lift_zero (h : TwoNew a b l) (m : v ∈ plus (a::l)) :
    j a b v ∈ floorS a b (a::b::l) := by
  rw [←floorS_perm (List.Perm.swap _ _ _)]
  exact h.insert.join_plus m

lemma Remote.split_join (g : Remote x y a b) (v : V I) :
    phi x y (j a b v) = j a b (phi x y v) := by
  rw [phi,LinearMap.comp_apply,LinearMap.comp_apply,g.jj,g.transpose.join]

omit [DecidableEq I] in
lemma Quad.in_smaller (h : Quad a b x y l) : Insertion x y (a::x::l) := by
  have k := h.order_insert
  obtain ⟨p,t⟩ := List.nodup_cons.mp k.nd
  exact ⟨List.nodup_cons.mpr ⟨fun m => p (List.mem_cons_of_mem _ m),(List.nodup_cons.mp t).2⟩,
    by simp,fun m => k.fresh (by simp at m ⊢;tauto)⟩

lemma Quad.map_diff (h : Quad a b x y l) (m : v ∈ floorS a b (a::b::x::l)) :
    phi x y v ∈ floorS a b (a::b::x::y::l) := by
  obtain ⟨r,hr,_,⟨s,hs,rfl⟩,rfl⟩ := mem_sup.mp m
  rw [map_add,h.remote.split_diff,←floorS_perm h.new_order]
  exact add_mem (mem_sup_left (h.order_insert.split_rel (plus_rel _ hr)))
    (mem_sup_right (S_mem _ _ (h.order_insert.phi_words hs)))

theorem Quad.intersection (h : Quad a b x y l) (even : l.length%2=0) (big : 2≤l.length)
    (m : v ∈ words (a::b::x::l)) (k : u ∈ splitSpace a b (a::b::x::y::l))
    (q : u + phi x y v ∈ Q (a::b::x::y::l)) :
    u + phi x y v ∈ plus (a::b::x::y::l) := by
  have t := split_S _ _ _ k
  have d : diff a b v ∈ Q (a::b::x::l) := by
    have z := h.left.diff_Q q
    rw [map_add,diff_S t,zero_add,h.remote.transpose.split] at z
    exact h.order_insert.detect (h.old_pair.pair.diff_mem m) ((Q_perm h.new_order).ge z)
  have j₀ : phi x y v ∈ floorJ a b (a::b::x::y::l) :=
    (Submodule.add_mem_iff_right _ (show u ∈ floorJ a b (a::b::x::y::l) from mem_sup_right (mem_sup_left t))).mp
      (h.left.plus_J.le (invisible_J h.left q))
  obtain ⟨w,hw,g⟩ := h.old_pair.rec_adj (h.pull_J even big m j₀) d
  have b₀ := split_plus h.in_smaller hw
  rw [plus_perm (show (y::a::x::l).Perm (a::x::y::l) from (List.perm_middle (l₁:=[a,x]) (l₂:=l) (a:=y)).symm)] at b₀
  have r := h.map_diff g
  rw [map_add,h.remote.transpose.split_join] at r
  have e := (Submodule.add_mem_iff_left _ (h.first.lift_zero b₀)).mp r
  exact h.left.floor_zero (by simp) (by simp;omega) (add_mem (mem_sup_right t) e) q

lemma Quad.image (h : Quad a b x y l) (m : u ∈ splitSpace x y (a::b::x::y::l)) :
    ∃ v ∈ words (a::b::x::l), phi x y v=u := by
  rw [splitSpace,←adj_perm _ _ h.new_order,←h.order_insert.j_range,←Submodule.map_comp] at m
  exact m

theorem Quad.split_sum (h : Quad a b x y l) (even : l.length%2=0) (big : 2≤l.length)
    (m : v ∈ Q (a::b::x::y::l))
    (k : v ∈ plus (a::b::x::y::l) ⊔ splitSpace a b (a::b::x::y::l) ⊔
      splitSpace x y (a::b::x::y::l)) : v ∈ plus (a::b::x::y::l) := by
  rw [sup_assoc] at k
  obtain ⟨r,hr,t,ht,rfl⟩ := mem_sup.mp k
  obtain ⟨u,hu,s,hs,rfl⟩ := mem_sup.mp ht
  obtain ⟨w,hw,rfl⟩ := h.image hs
  have z := (Submodule.add_mem_iff_right _ (plus_Q h.nd hr)).mp m
  exact add_mem hr (h.intersection even big hw hu z)

end
end Br4.LV

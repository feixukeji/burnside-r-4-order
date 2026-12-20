import SymmetricStep

/-! An interchange away from the chosen pair lowers the filtration
on the common kernel. Three such interchanges give zero modulo the
ordinary relations. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {a b c x y : I} {l : List I} {u : V I}
set_option maxHeartbeats 950000

structure Remote (x y a b : I) : Prop where
  xa : x≠a
  xb : x≠b
  ya : y≠a
  yb : y≠b

omit [DecidableEq I] in
lemma Remote.transpose (g : Remote x y a b) : Remote a b x y :=
  ⟨g.xa.symm,g.ya.symm,g.xb.symm,g.yb.symm⟩

lemma Remote.short (g : Remote x y a b) (p : Pair a b l) : Pair a b (l.erase y) :=
  ⟨p.nd.erase _,(List.mem_erase_of_ne g.ya.symm).mpr p.left,
    (List.mem_erase_of_ne g.yb.symm).mpr p.right,p.ne⟩

lemma Remote.join (g : Remote x y a b) (v : V I) :
    diff a b (j x y v) = j x y (diff a b v) := by
  rw [diff_eq,diff_eq,tau,rename_j _ (Equiv.swap a b).injective,
    Equiv.swap_apply_of_ne_of_ne g.xa g.xb,Equiv.swap_apply_of_ne_of_ne g.ya g.yb,map_add]

lemma Remote.split (g : Remote x y a b) (v : V I) :
    diff a b (phi x y v) = phi x y (diff a b v) := by
  rw [diff_eq,diff_eq,tau,rename_phi _ (Equiv.swap a b).injective,
    Equiv.swap_apply_of_ne_of_ne g.xa g.xb,Equiv.swap_apply_of_ne_of_ne g.ya g.yb,map_add]

lemma Remote.swap (g : Remote x y a b) (v : V I) :
    diff a b (diff x y v) = diff x y (diff a b v) := by
  rw [diff_eq a b,diff_eq a b,tau,rename_diff _ (Equiv.swap a b).injective,
    Equiv.swap_apply_of_ne_of_ne g.xa g.xb,Equiv.swap_apply_of_ne_of_ne g.ya g.yb,map_add]

lemma Remote.ends_zero (g : Remote x y a b) (v : V I) : ends x y (diff a b v)=0 := by
  have e : EndTest.mark x y ∘ Equiv.swap a b = EndTest.mark x y := by
    funext i
    by_cases h : i=a
    · subst i;simp [EndTest.mark,g.xa.symm,g.xb.symm,g.ya.symm,g.yb.symm]
    by_cases k : i=b
    · subst i;simp [EndTest.mark,g.xa.symm,g.xb.symm,g.ya.symm,g.yb.symm]
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h k]
  induction v using all_ind with
  | z => simp
  | a _ _ m n => rw [map_add,map_add,m,n,add_zero]
  | m w =>
    rw [diff_wt,map_add,ends_wt,ends_wt,add_zero_iff,EndTest.test,EndTest.test,List.map_map,e]

lemma Remote.S_lower (g : Remote x y a b) (p : Pair x y l) (s : Pair a b l)
    (big : 4 ≤ l.length) (m : u ∈ S x y l) :
    diff a b u ∈ rel l ⊔ splitSpace x y l := by
  obtain ⟨v,hv,rfl⟩ := m
  rw [g.swap]
  exact (sup_le_sup_right (plus_rel _) _) (p.delta_zero big (s.diff_mem hv) (g.ends_zero v))

lemma Remote.first (g : Remote x y a b) (p : Pair x y l) (s : Pair a b l)
    (h : InJ l) (ih : Fixed (l.erase y)) (m : u ∈ Q l) :
    diff a b u ∈ rel l ⊔ S x y l := by
  obtain ⟨v,hv,k⟩ := p.hidden_adj h m
  have r : diff a b (u+j x y v) ∈ rel l ⊔ S x y l := by
    obtain ⟨r,hr,_,⟨t,ht,rfl⟩,e⟩ := mem_sup.mp k
    rw [←e,map_add,g.swap]
    exact add_mem (mem_sup_left (plus_rel _ (s.rel_diff hr))) (mem_sup_right (S_mem _ _ (s.diff_mem ht)))
  rw [map_add,g.join] at r
  have z := p.previous.join_rel (ih a b (g.short s) _ hv)
  rw [rel_perm (List.perm_cons_erase p.right).symm,S_perm _ _ (List.perm_cons_erase p.right).symm] at z
  exact (Submodule.add_mem_iff_left _ z).mp r

lemma Remote.second (g : Remote x y a b) (p : Pair x y l) (s : Pair a b l)
    (big : 4 ≤ l.length) (m : u ∈ rel l ⊔ S x y l) :
    diff a b u ∈ rel l ⊔ splitSpace x y l := by
  obtain ⟨r,hr,t,ht,rfl⟩ := mem_sup.mp m
  rw [map_add]
  exact add_mem (mem_sup_left (plus_rel _ (s.rel_diff hr))) (g.S_lower p s big ht)

lemma Remote.third (g : Remote x y a b) (p : Pair x y l) (s : Pair a b l)
    (ih : Fixed (l.erase y)) (m : u ∈ Q l) (n : u ∈ rel l ⊔ splitSpace x y l) :
    diff a b u ∈ rel l := by
  obtain ⟨r,hr,t,ht,rfl⟩ := mem_sup.mp n
  have k := (Submodule.add_mem_iff_right _ (rel_Q p.nd hr)).mp m
  obtain ⟨v,hv,rfl⟩ := p.split_invisible ht k
  rw [map_add,g.split]
  have z := p.previous.split_rel (ih _ _ (g.short s) _ hv)
  rw [plus_perm (List.perm_cons_erase p.right).symm] at z
  exact plus_rel _ (add_mem (s.rel_diff hr) z)

lemma Remote.three (g : Remote x y a b) (e : Remote x y b c)
    (p : Pair x y l) (s : Pair a b l) (t : Pair b c l)
    (big : 4 ≤ l.length) (h : InJ l) (ih : Fixed (l.erase y)) (m : u ∈ Q l) :
    diff a b (diff b c (diff a b u)) ∈ rel l :=
  g.third p s ih (t.diff_Q (s.diff_Q m)) (e.second p t big (g.first p s h ih m))

end
end Br4.LV

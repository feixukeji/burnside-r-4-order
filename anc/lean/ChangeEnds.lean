import PairBraid

/-! Put the distinguished actors at the initial and output terminals.
Interchange becomes reversal and adjacent insertion becomes a product
of two Lie monomials on the complementary branches. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l s t r w : List I} {v : V I}
set_option maxHeartbeats 1050000

def change (x y : I) := rev.comp ((rot y).comp (rev.comp (rot x)))
lemma change_def (x y : I) (v : V I) :
    change x y v = rev (rot y (rev (rot x v))) := rfl

lemma Pair.change_mem (_p : Pair x y l) (m : v ∈ words l) : change x y v ∈ words l :=
  rev_mem (rot_words (rev_mem (rot_words m _)) _)

lemma Pair.change_rel (p : Pair x y l) (m : v ∈ rel l) : change x y v ∈ rel l :=
  rev_rel (rot_rel p.nd p.right (rev_rel (rot_rel p.nd p.left m)))

lemma Pair.change_onto (p : Pair x y l) (m : v ∈ Q l) :
    ∃ u ∈ Q l, change x y u=v := by
  have a := rev_Q m
  have b := rot_Q p.nd p.right a
  have g := rev_Q b
  refine ⟨_,rot_Q p.nd p.left g,?_⟩
  rw [change_def,rot_sq p.nd p.left (Q_sub _ g),rev_rev,rot_sq p.nd p.right (Q_sub _ a),rev_rev]

lemma change_at (p : Pair x y l) (q : (s++x::(t++y::r)).Perm l) :
    change x y (wt (s++x::(t++y::r))) =
      dyn x (wt s)⊙wt t⊙dyn y (wt r.reverse) := by
  obtain ⟨a,b,c,d,e,g⟩ := split_support p q
  have off : y ∉ r.reverse := by simpa
  have k : wt (t++y::r) = wt t⊙wt [y]⊙wt r := by simp
  rw [change_def,rot_at a (by simp [c,p.ne,e]),k,←mul_assoc,←mul_assoc,rev_mul,rev_mul,
    rev_wt,rev_wt,List.reverse_singleton,←mul_assoc,
    rot_mul (avoid_last off) (lacks (rev_mem (words_mul (dyn_words _ (word _)) (word _)))
      (by simp [b,p.ne.symm,d] : y ∉ (x::s)++t)),rev_mul,rev_rev,(prim_dyn _ _).reverse]

lemma change_other (p : Pair x y l) (q : (s++x::(t++y::r)).Perm l) :
    change x y (wt ((s++x::(t++y::r)).map (Equiv.swap x y))) =
      rev (change x y (wt (s++x::(t++y::r)))) := by
  obtain ⟨a,b,c,d,e,g⟩ := split_support p q
  have off : y ∉ r.reverse := by simpa
  have k := avoid_mul (avoid_dyn b p.ne) (avoid_last d)
  have e (a : V I) : rev (dyn y a) = dyn y a := by
    induction a using all_ind with
    | z => simp
    | a _ _ g h => rw [map_add,map_add,g,h]
    | m w => exact (prim_dyn _ _).reverse
  rw [change_at p q,change_def,rotate_exchange p q,rev_mul,rev_wt,e,
    ←mul_nil (wt r.reverse ⊙ _),rot_interchange (avoid_last off) (avoid_last (by simp)) k,mul_nil]

theorem Pair.change_swap (p : Pair x y l) (m : v ∈ words l) :
    change x y (tau x y v) = rev (change x y v) := by
  refine eq_on (f:=(change x y).comp (tau x y)) (g:=rev.comp (change x y)) m ?_
  intro w q
  obtain ⟨s,t,r,g,e⟩ := p.both_orders q
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  rcases e with rfl|rfl
  · rw [tau_wt,change_other p g]
  rw [←tau_wt,tau_sq,tau_wt,change_other p g,rev_rev]

def branches (l : List I) := span F {u : V I | ∃ x y s t, ((x::s)++y::t).Perm l ∧
  u=dyn x (wt s)⊙dyn y (wt t)}
def twists (l : List I) := (words l).map (LinearMap.id + rev)
def endParts (l : List I) := twists l ⊔ branches l

lemma Pair.swap_parts (p : Pair x y l) (m : v ∈ S x y l) : change x y v ∈ twists l := by
  obtain ⟨u,h,rfl⟩ := m
  rw [diff_eq,map_add,p.change_swap h]
  exact ⟨_,p.change_mem h,rfl⟩

lemma Pair.adj_parts (p : Pair x y l) : adj x y l ≤ (branches l).comap (change x y) := by
  apply adj_le
  intro s r q
  have e := change_at (t:=[]) p q
  rw [mul_nil] at e
  have ord : ((x::s)++y::r.reverse).Perm l := by
    have k := ((List.reverse_perm r).cons y).append_left (x::s)
    exact k.trans (List.perm_middle.symm.trans q)
  exact subset_span ⟨x,y,s,r.reverse,ord,e⟩

def InJ (l : List I) := ∀ x y, Pair x y l → Q l ≤ floorJ x y l

theorem Pair.at_ends (p : Pair x y l) (j : Q l ≤ floorJ x y l) :
    Q l ≤ rel l ⊔ endParts l := by
  intro v m
  obtain ⟨u,k,rfl⟩ := p.change_onto m
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp (j k)
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_sup.mp hb
  rw [map_add,map_add]
  exact mem_sup.mpr ⟨_,p.change_rel ha,_,mem_sup.mpr
    ⟨_,p.swap_parts hc,_,p.adj_parts hd,rfl⟩,rfl⟩

end
end Br4.LV

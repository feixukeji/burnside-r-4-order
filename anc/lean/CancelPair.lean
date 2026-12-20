import TripleFold
import TripleVector

/-! Eliminating a contracted pair. A second pair can be made adjacent inside the opposite-end word. -/
namespace Br4.LV
open Submodule Module
noncomputable section
variable {I C : Type} [DecidableEq I] [AddCommGroup C] [Module F C]
variable {x y z a b' : I} {l w s t : List I} {v : V I} {g : V I →ₗ[F] C}
set_option maxHeartbeats 1100000

structure Cancel (x y : I) (l : List I) (g : V I →ₗ[F] C) : Prop where
  pair : Pair x y l
  trivial : floorJ x y l ≤ LinearMap.ker g

lemma Cancel.adj (c : Cancel x y l g) :
    LV.adj x y l ≤ LinearMap.ker g :=
  le_trans le_sup_right (le_trans le_sup_right c.trivial)
lemma Cancel.S (c : Cancel x y l g) :
    LV.S x y l ≤ LinearMap.ker g :=
  le_trans le_sup_left (le_trans le_sup_right c.trivial)
lemma Cancel.rel (c : Cancel x y l g) :
    LV.rel l ≤ LinearMap.ker g := le_trans le_sup_left c.trivial

lemma Cancel.order (c : Cancel x y l g) (q : w.Perm l) : Cancel x y w g :=
  ⟨c.pair.order q,by rw [floorJ_perm _ _ q];exact c.trivial⟩

lemma Cancel.shrink (c : Cancel x y (x::y::l) g)
    (ne : l ≠ []) : Q l ≤ LinearMap.ker (g.comp (front x y)) := by
  have h : TwoNew x y l := ⟨c.pair.nd⟩
  rw [←separated_kernel h ne]
  intro u m
  rw [LinearMap.mem_ker,LinearMap.comp_apply]
  exact c.trivial m.2

lemma Cancel.short_K (c : Cancel x y (x::y::l) g)
    (m : v ∈ plus (x::y::l) ⊔ K x y (x::y::l)) :
    g v ∈ (words l).map (g.comp (front x y)) := by
  have h : TwoNew x y l := ⟨c.pair.nd⟩
  have t : plus (x::y::l) ≤ (words l).map (front x y) ⊔ floorJ x y (x::y::l) :=
    (plus_rel _).trans (le_trans le_sup_left le_sup_right)
  obtain ⟨_,⟨w,mw,rfl⟩,v,mv,rfl⟩ := mem_sup.mp ((sup_le t h.representatives) m)
  rw [map_add,LinearMap.mem_ker.mp (c.trivial mv),add_zero]
  exact ⟨w,mw,rfl⟩

theorem Cancel.surject (c : Cancel x y (x::y::l) g) (m : v ∈ words (x::y::l))
    (e : ends x y v=1) (z : g v=0) :
    (words (x::y::l)).map g ≤ (words l).map (g.comp (front x y)) := by
  have b := c.short_K (c.pair.end_decomp (.refl _) m)
  rw [map_add,z,zero_add,e,one_smul] at b
  rintro _ ⟨w,mw,rfl⟩
  have k := c.short_K (c.pair.end_decomp (.refl _) mw)
  rw [map_add,map_smul] at k
  exact (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ b)).mp k

theorem Cancel.remove (c : Cancel x y (x::y::a::b'::l) g)
    (d : Cancel a b' (x::y::a::b'::l) g) :
    (words (x::y::a::b'::l)).map g ≤ (words (a::b'::l)).map (g.comp (front x y)) := by
  have o := c.pair.end_order (.refl _)
  refine c.surject (atom o) (Fold.ends_pair (o.nodup_iff.mpr c.pair.nd)) ?_
  have h := d.adj (subset_span (show wt (x::a::b'::l++[y]) ∈
    {u | ∃ s t, (s++a::b'::t).Perm (x::y::a::b'::l) ∧ u=wt (s++a::b'::t)}
      from ⟨[x],l++[y],o,rfl⟩))
  exact h

theorem Cancel.bound (c : Cancel x y (x::y::l) g) (ne : l≠[]) :
    finrank F ↥((words (x::y::l)).map g) ≤ Br4.b (l.length+1)+1 := by
  have h : TwoNew x y l := ⟨c.pair.nd⟩
  have k := h.rank_K ne
  rw [exact_image h.nd (List.length_pos_iff.mpr ne)] at k
  have t := rank_null (words (x::y::l)) g
  have m := finrank_mono (le_inf (show floorJ x y (x::y::l) ≤ words (x::y::l) from
    sup_le (rel_words _) c.pair.J_sub) c.trivial)
  have r := h.rank_all
  omega

end
end Br4.LV

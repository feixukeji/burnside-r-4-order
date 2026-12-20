import SingleSplit

/-! Simultaneous induction on the number of actors.
This establishes the separated quotient, invariance of the common
kernel and the single-split assertion in the ordinary presentation. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y z : I} {l : List I} {u : V I}
set_option maxHeartbeats 900000

theorem stable (nd : l.Nodup) (pos : 1 ≤ l.length) : Stable l := by
  induction l using WellFounded.induction (InvImage.wf List.length Nat.lt_wfRel.wf) with
  | h l ih =>
    by_cases k : l.length ≤ 3
    · exact small nd pos k
    have large : 4 ≤ l.length := by omega
    have known : Below I l.length := fun w n m b => ih w b n m
    have joined := known.joined nd (by omega : 3 ≤ l.length) (by omega)
    have fixed := known.fixed large
    refine ⟨joined,joined.cyclic nd (by omega),fixed l nd rfl,?_⟩
    apply joined.kills (fixed l nd rfl) (by omega) nd
    intro z off
    have n := List.nodup_cons.mpr ⟨off,nd⟩
    exact alternating rfl large (known.joined n (by simp;omega) le_rfl) fixed

theorem split_vanish (h : Insertion x y l) (m : u ∈ Q l) :
    phi x y u ∈ rel (y::l) :=
  ((stable h.nd (List.length_pos_of_mem h.old)).killed y h.fresh u m).2.2 x h.old

theorem split_kernel (h : Insertion x y l) (m : u ∈ words l) :
    phi x y u ∈ rel (y::l) ↔ u ∈ Q l :=
  ⟨fun g => h.detect m (rel_Q h.pair.nd g),split_vanish h⟩

theorem split_trivial (p : Pair x y l) (m : u ∈ splitSpace x y l) (k : u ∈ Q l) :
    u ∈ rel l := by
  obtain ⟨v,hv,rfl⟩ := p.split_invisible m k
  have e := split_vanish p.previous hv
  rwa [rel_perm (List.perm_cons_erase p.right).symm] at e

theorem invisible_J (p : Pair x y l) : Q l ≤ plus l ⊔ J x y l := by
  rw [p.plus_J]
  exact (stable p.nd (List.length_pos_of_mem p.left)).joined _ _ p

theorem actor_fixed (p : Pair x y l) (m : u ∈ Q l) : diff x y u ∈ rel l :=
  (stable p.nd (List.length_pos_of_mem p.left)).fixed _ _ p _ m

theorem odd_injective (p : Pair x y l) (even : l.length%2=0) (big : 4 ≤ l.length)
    (m : u ∈ S x y l) (k : u ∈ Q l) : u ∈ rel l := by
  obtain ⟨v,hv,rfl⟩ := m
  have e := p.delta_zero big hv (p.odd_diff even hv k)
  obtain ⟨a,ha,b,hb,g⟩ := mem_sup.mp e
  rw [←g] at k ⊢
  have bq := (Submodule.add_mem_iff_right _ (plus_Q p.nd ha)).mp k
  exact add_mem (plus_rel _ ha) (split_trivial p hb bq)

theorem separated_kernel (h : TwoNew x y l) (ne : l ≠ []) :
    words l ⊓ (floorJ x y (x::y::l)).comap (front x y) = Q l :=
  (h.previous (stable h.nd (List.length_pos_iff.mpr ne))).kernel_eq h ne

theorem separated_image (h : TwoNew x y l) (ne : l ≠ []) :
    (words l).map (front x y) ⊔ floorJ x y (x::y::l) =
      rel (x::y::l) ⊔ K x y (x::y::l) := by
  have z : floorJ x y (x::y::l) ≤ rel (x::y::l) ⊔ K x y (x::y::l) :=
    sup_le_sup_left le_sup_left _
  refine le_antisymm (sup_le ?_ z) (sup_le (le_trans le_sup_left le_sup_right) h.representatives)
  apply map_le_iff_le_comap.mpr
  apply words_le
  intro w p
  rw [mem_comap]
  cases w with
  | nil => exact (ne (List.perm_nil.mp p.symm)).elim
  | cons a t =>
    have k := p.mem_iff.mp List.mem_cons_self
    exact (aff_eq z (h.move_mod k (atom p))).mp (mem_sup_right (h.sep_K k (atom p)))

end
end Br4.LV

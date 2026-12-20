import ReverseLists

/-! The induction step for K/J in the word presentation. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l w : List I} {u : V I}

lemma TwoNew.cyclic_mod (h : TwoNew x y l) (m : u ∈ cycles l ⊔ rel l) :
    frame [x] [y] u + front x y (rev u) ∈ floorJ x y (x::y::l) := by
  obtain ⟨v,hv,a,ha,rfl⟩ := mem_sup.mp m
  rw [map_add,map_add,map_add,add_add_add_comm]
  apply add_mem (h.cyclic hv)
  have z := prop_plus _ (frame_rel ha [x] [y] (by simp))
  rw [plus_perm (by simp : ([x]++l++[y]).Perm (x::y::l))] at z
  exact add_mem (mem_sup_left (plus_rel _ z)) (h.descends (rev_rel ha))

/-- The two inputs from the earlier stage of the induction. -/
structure Previous (x y : I) (l : List I) : Prop where
  cyclic : Cyclic l
  kill : DoubleKill x y l

theorem Previous.insertion (h : TwoNew x y l) (p : Previous x y l) (m : u ∈ Q l) :
    front x y u ∈ floorJ x y (x::y::l) := by
  have s := rev_Q m
  have eq := h.cyclic_mod (p.cyclic s)
  rw [rev_rev] at eq
  exact (aff_eq le_rfl eq).mp (mem_sup_left (p.kill s))

theorem TwoNew.kernel_forward (h : TwoNew x y l) (ne : l ≠ []) (m : u ∈ words l)
    (k : front x y u ∈ floorJ x y (x::y::l)) : u ∈ Q l :=
  mem_col.mpr ⟨m,(h.trace_front ne m).symm.trans (h.trace_floor k)⟩

theorem Previous.Q_in_J (h : TwoNew x y l) (p : Previous x y l) (ne : l≠[]) :
    Q (x::y::l) ≤ floorJ x y (x::y::l) := by
  intro v m
  obtain ⟨t,k,e⟩ := h.decompose_Q ne m
  exact (aff_eq le_rfl e).mpr (p.insertion h k)

theorem Previous.kernel_eq (h : TwoNew x y l) (p : Previous x y l) (ne : l ≠ []) :
    words l ⊓ (floorJ x y (x::y::l)).comap (front x y) = Q l := by
  ext a
  exact ⟨fun g => h.kernel_forward ne g.1 g.2,fun m => ⟨Q_sub _ m,p.insertion h m⟩⟩

end
end Br4.LV

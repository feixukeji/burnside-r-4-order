import PointOrder

/-! Polarization with exactly one doubled label, before projecting the cubic quotient onto path readings. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

open Subgroup

def present (h : 4≤ i) (p : Profile s i) :=
  test h (Cubic.equivalence i (by omega)).symm.toMonoidHom p

def symbol (h : 4≤ i) :=
  (Cubic.equivalence i (by omega)).symm.toMonoidHom.comp (projectFull i)

lemma present_paths (h : 4≤ i) (p : Profile s i) (v : Space s i) :
    inspect h p v=Plane.readings (present h p v) := rfl

lemma symbol_at (hi : 4≤ i) {w : Cubic.W i} (h : w.Perm (Cubic.letters i)) :
    symbol hi (coord i (0::w))=PairSpaces.atom w := by
  let u := Cubic.equivalence i (by omega) (PairSpaces.atom w)
  have len := h.length_eq.trans (Cubic.len _)
  have e : projectFull i (coord i (0::w)) = u := by
    apply Marks.injective i (by omega)
    have m : (0::w).Perm (List.finRange (i+1)) := by rw [←Cubic.root];exact h.cons _
    let R : (Marks.evaluate i).range := ⟨Cubic.realization i (Cubic.basis w),by
      rw [←Cubic.range_eq];exact ⟨_,rfl⟩⟩
    let E := MonoidHom.ofInjective (Marks.injective i (by omega))
    refine Eq.trans ?_ (congrArg Subtype.val (E.apply_symm_apply R)).symm
    change Marks.toMarked (i+1) (keep (i+1) i (i+1) (coord i (0::w))).val =
      Cubic.realization i (Cubic.basis w)
    rw [keep_coord _ (by simp [len]),if_pos m,coord_val (by simp [len]),Cubic.on_basis h]
    rw [evalList,List.foldl_map]
    exact Marks.act_map (Marks.mark (i+1)) x (x 0) w
  rw [symbol,MonoidHom.comp_apply,e,MulEquiv.coe_toMonoidHom]
  exact MulEquiv.symm_apply_apply _ _

lemma present_expansion (hi : 4 ≤ i) (p : Profile s i) (z : FullInput s i) :
    present hi p (generator z) =
      ∏ w ∈ Plane.lifts (List.finRange (i+1)) (plan p) (inputsList s i z.val), symbol hi (coord i w) := by
  have eq : (choices (plan p) z.val).toFinset =
      Plane.lifts (List.finRange (i+1)) (plan p) (inputsList s i z.val) := by
    ext w
    rw [List.mem_toFinset,choices_iff,Plane.lifts_iff,and_comm]
  rw [←eq,List.prod_toFinset _ (choices_nodup _ _)]
  change (Cubic.equivalence i (by omega)).symm.toMonoidHom (polar (plan p) (entry s i z.val)) = _
  rw [←project_fixed (polar (plan p) (entry s i z.val)),formula,map_list_prod,
    map_list_prod,List.map_map,List.map_map]
  rfl

structure DoublePlan (p : Profile s i) (a b : Fin (i+1)) (l : Cubic.W i) : Prop where
  once : p.val.count (initial p)=1
  perm : (a::b::l).Perm (Cubic.letters i)
  two : Plane.Double a b l (plan p)
  nodup : (l.map (plan p)).Nodup

variable {p : Profile s i} {a b : Fin (i+1)} {l w : Cubic.W i}

lemma DoublePlan.pair (t : DoublePlan p a b l) : TwoNew a b l :=
  ⟨t.perm.nodup_iff.mpr (List.nodup_cons.mp (Cubic.nod i)).2⟩

lemma DoublePlan.fiber (t : DoublePlan p a b l) (q : w.Perm (a::b::l)) :
    Plane.lifts (Cubic.letters i) (plan p) (w.map (plan p)) = {w,w.map (Equiv.swap a b)} := by
  ext r
  rw [mem_insert,mem_singleton]
  constructor
  · intro m
    obtain ⟨g,e⟩ := Plane.lifts_iff.mp m
    exact t.two.two_words t.nodup q (Plane.lifts_iff.mpr ⟨g.trans t.perm.symm,e⟩)
  rintro (rfl|rfl)
  · exact Plane.lifts_iff.mpr ⟨q.trans t.perm,rfl⟩
  exact Plane.lifts_iff.mpr ⟨(t.pair.pair.reorder q).trans t.perm,t.two.swap_map _⟩

lemma DoublePlan.pair_val (t : DoublePlan p a b l) (hi : 4≤ i) (z : FullInput s i)
    (q : w.Perm (a::b::l)) (n : inputsList s i z.val=initial p::w.map (plan p)) :
    present hi p (generator z)=(realize i (diff a b (wt w))).toMul := by
  have ne : w ≠ w.map (Equiv.swap a b) := by
    intro e
    have r : w.map id = w.map (Equiv.swap a b) := (List.map_id w).trans e
    have k := List.map_inj_left.mp r a (q.mem_iff.mpr List.mem_cons_self)
    exact t.two.diff (by simpa using k)
  rw [present_expansion,n,←Cubic.root]
  erw [Plane.single_root (fun r => symbol hi (coord i r)) (no_other t.once),t.fiber q,
    prod_insert (by simp [ne]),prod_singleton,symbol_at hi (q.trans t.perm),
    symbol_at hi ((t.pair.pair.reorder q).trans t.perm)]
  rw [diff_wt,map_add,realize_wt,realize_wt,toMul_add];rfl

end
end Br4.Polar

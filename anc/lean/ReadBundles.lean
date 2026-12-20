import BundleInduction

/-! Reading bundles on actual polarized group words. On the whole
layer first project onto the common deletion kernel. -/
namespace Br4.Polar
open Burnside Subgroup Finset Lists
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1300000

lemma as_input (w : Letters s) (e : w.length=i+1) :
    ∃ z : Inputs s i, inputsList s i z = w := by
  induction i generalizing w with
  | zero =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp e
    exact ⟨a,rfl⟩
  | succ i ih =>
    induction w using List.reverseRecOn with
    | nil => simp at e
    | append_singleton w a _ =>
      obtain ⟨z,rfl⟩ := ih w (by simpa using e)
      exact ⟨(z,a),rfl⟩

lemma as_full (p : Profile s i) (v : Letters s) (m : (v : Multiset (Fin s))=p.val) :
    ∃ z : FullInput s i, label z=p ∧ inputsList s i z.val = v := by
  obtain ⟨z,rfl⟩ := as_input (i:=i) v (by rw [←Multiset.coe_card,m,card_profile])
  have h : Finset.range s ⊆ letters s i z := by
    intro j hj
    let k : Fin s := ⟨j,mem_range.mp hj⟩
    apply (inputs_mem s i z k).mpr
    change k ∈ (↑(inputsList s i z) : Multiset (Fin s))
    rw [m];exact (mem_filter.mp p.property).2 _
  exact ⟨⟨z,h⟩,Subtype.ext m,rfl⟩

def projectFull (i : ℕ) : layer (i+1) i →* Marks.multilinear (i+1) :=
  (keep (i+1) i (i+1)).codRestrict _ (fun _ => Engel.keep_lands _ _ _)

lemma project_fixed (v : Marks.multilinear (i+1)) : projectFull i v.val = v :=
  Subtype.ext (keep_fixed (i+1) i (i+1) _ v.property)

def scan (hi : 4 ≤ i) := (paths hi).comp (projectFull i)
def reading (hi : 4 ≤ i) (w : Letters (i+1)) := scan hi (coord i w)

lemma at_atom (hi : 4 ≤ i) {w : Letters (i+1)} (h : w.Perm (Cubic.letters i)) :
    reading hi (0::w) = Plane.column (Cubic.letters i) w := by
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
  rw [reading,scan,MonoidHom.comp_apply,e,paths,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom]
  unfold u
  rw [MulEquiv.symm_apply_apply]
  exact Plane.readings_atom h

theorem read_expansion (hi : 4 ≤ i) (p : Profile s i) (z : FullInput s i) :
    inspect hi p (generator z) =
      ∏ w ∈ Plane.lifts (List.finRange (i+1)) (plan p) (inputsList s i z.val), reading hi w := by
  have eq : (choices (plan p) z.val).toFinset =
      Plane.lifts (List.finRange (i+1)) (plan p) (inputsList s i z.val) := by
    ext w
    rw [List.mem_toFinset,choices_iff,Plane.lifts_iff,and_comm]
  rw [←eq,List.prod_toFinset _ (choices_nodup _ _)]
  change paths hi (polar (plan p) (entry s i z.val)) = _
  rw [←project_fixed (polar (plan p) (entry s i z.val)),formula,map_list_prod,
    map_list_prod,List.map_map,List.map_map]
  rfl

theorem read_in (hi : 4 ≤ i) (p : Profile s i) (v : Letters s)
    (q : v.Perm ((List.finRange (i+1)).map (plan p))) :
    (∏ w ∈ Plane.lifts (List.finRange (i+1)) (plan p) v, reading hi w) ∈
      (profile p).map (inspect hi p) := by
  obtain ⟨z,e,w⟩ := as_full p v ((Multiset.coe_eq_coe.mpr q).trans (plan_eq p))
  exact ⟨generator z,Subgroup.subset_closure ⟨z,e,rfl⟩,(read_expansion hi p z).trans (by rw [w])⟩

end
end Br4.Polar

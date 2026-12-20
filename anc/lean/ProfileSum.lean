import PolarDescent

/-! Linear algebra of simultaneous polarizations. The source subgroups
may intersect. Only the cross evaluations are required to vanish. -/
namespace Br4.Polar
open Subgroup Finset
variable {I G H : Type*} [Fintype I] [CommGroup G] [CommGroup H]

def collect (f : I → G →* H) : G →* (I → H) where
  toFun g i := f i g
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

def assemble (V : I → Subgroup G) : ((i : I) → ↥(V i)) →* G where
  toFun x := ∏ i, (x i).val
  map_one' := by simp
  map_mul' _ _ := by simp [Finset.prod_mul_distrib]

lemma assemble_onto (V : I → Subgroup G) (spans : iSup V = ⊤) :
    Function.Surjective (assemble V) := by
  classical
  rw [←MonoidHom.range_eq_top,eq_top_iff,←spans,iSup_le_iff]
  intro i u hu
  refine ⟨Pi.mulSingle i (⟨u,hu⟩ : V i),?_⟩
  change (∏ j, (Pi.mulSingle (M:=fun j => ↥(V j)) i (⟨u,hu⟩ : V i) j).val) = u
  rw [prod_eq_single_of_mem i (mem_univ _),Pi.mulSingle_eq_same]
  intro j _ ne;rw [Pi.mulSingle_eq_of_ne ne];rfl

variable (V : I → Subgroup G) (f : I → G →* H)
    (spans : iSup V = ⊤) (cross : ∀ i j, i ≠ j → V j ≤ (f i).ker)

include cross in
lemma on_assembled (u : (i : I) → V i) (j : I) :
    f j (assemble V u) = f j (u j) := by
  change f j (∏ i, (u i).val) = _
  rw [map_prod,prod_eq_single_of_mem j (mem_univ j)]
  exact fun i _ ne => MonoidHom.mem_ker.mp (cross j i ne.symm (u i).property)

include spans cross in
theorem kernel_join :
    (collect f).ker = ⨆ i, (V i ⊓ (f i).ker) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨u,rfl⟩ := assemble_onto V spans x
    rw [MonoidHom.mem_ker] at hx
    change (∏ i, (u i).val) ∈ _
    apply Subgroup.prod_mem
    intro i _
    apply mem_iSup_of_mem i
    exact ⟨(u i).property,MonoidHom.mem_ker.mpr
      ((on_assembled V f cross u i).symm.trans (congrFun hx i))⟩
  · apply iSup_le
    intro i g h
    rw [MonoidHom.mem_ker]
    funext j
    by_cases e : j=i
    · subst j;exact MonoidHom.mem_ker.mp h.2
    · exact MonoidHom.mem_ker.mp (cross j i e h.1)

include spans cross in
theorem product_range :
    Nat.card (collect f).range = ∏ i, Nat.card ((V i).map (f i)) := by
  classical
  have line (x : (collect f).range) (i : I) : x.val i ∈ (V i).map (f i) := by
    obtain ⟨_,a,ha⟩ := x
    obtain ⟨u,rfl⟩ := assemble_onto V spans a
    exact ⟨_,(u i).property,(on_assembled V f cross u i).symm.trans (congrFun ha i)⟩
  have fromLines (y : (i : I) → ↥((V i).map (f i))) :
      (fun i => (y i).val) ∈ (collect f).range := by
    have reach (i : I) : ∃ u : V i, f i u.val = (y i).val := by
      obtain ⟨x,hx,e⟩ := (y i).property
      exact ⟨⟨x,hx⟩,e⟩
    choose u hu using reach
    exact ⟨assemble V u,funext fun i => (on_assembled V f cross u i).trans (hu i)⟩
  let e : (collect f).range ≃ ((i : I) → ↥((V i).map (f i))) := {
    toFun := fun x i => ⟨_,line x i⟩
    invFun := fun y => ⟨_,fromLines y⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_pi]

end Br4.Polar

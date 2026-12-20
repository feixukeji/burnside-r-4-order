import VertexRun
import Lambda
import ProbeKernel

/-! The seven coordinate witnesses of Theorem 14 vanish under the
earlier affine probes at weight nine. This permits adding their ranks. -/
namespace Br4.Probes
open Burnside Burnside.Model Subgroup
attribute [local irreducible] Model.data
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

lemma pattern : ∀ i : Fin 7, (i::second i::rest i).Perm (List.finRange 7) := by decide
lemma length9 : ∀ i : Fin 7, (vertexWord i).length = 9 := by decide
lemma all9 : ∀ i j : Fin 7, j ∈ vertexWord i := by decide

abbrev K9 := killed 7 8 7
abbrev project9 := (layer 7 8).subtype.comp K9.subtype
noncomputable abbrev probe9 := stacked Model.data 8 tests7

lemma vertex_eq (i : Fin 7) :
    q 9 (Lists.evalList (vertexWord i)) = Engel.value 8 i i (second i) (rest i) := by
  have e := Engel.vertex_cube i (second i) (rest i) (pattern i)
  simp only [vertexWord,Lists.evalList,List.foldl_map,List.foldl_cons]
  exact e

lemma vertex_zero (i : Fin 7) :
    Engel.value 8 i i (second i) (rest i) ∈ probe9.ker.map project9 := by
  let u := Lists.projectLayer 7 8 ⟨Lists.evalList (vertexWord i),eval_mem (length9 i)⟩
  have h : u ∈ K9 := by
    intro j hj
    apply Subtype.ext
    change q 9 (Br4.erase 7 j (Lists.evalList (vertexWord i))) = 1
    rw [eval_full (all9 i) _ hj,map_one]
  refine ⟨⟨u,h⟩,?_,vertex_eq i⟩
  rw [SetLike.mem_coe,MonoidHom.mem_ker]
  change stack Model.data 8 tests7 u = 1
  rw [show stack Model.data 8 tests7 u = _ from stack_eq Model.data tests7 (length9 i),
    unseen_vertex]; rfl

theorem kernel9 : 2^7 ≤ Nat.card probe9.ker := by
  have h : probe9.ker.map project9 ≤ layer 7 8 := by
    rintro _ ⟨u,_,rfl⟩;exact u.val.property
  have z := Witness.separated Witness.allLive _ h (fun i =>
    ⟨_,vertex_zero i,fun j => Witness.vertex_read j _ _ _ (pattern i)⟩)
  rw [Nat.card_fin] at z
  let f := project9.restrict probe9.ker
  have eq : f.range = probe9.ker.map project9 := by
    change (project9.comp probe9.ker.subtype).range = _
    rw [MonoidHom.range_comp,subtype_range]
  rw [←eq] at z
  exact z.trans (Nat.card_le_card_of_surjective f.rangeRestrict f.rangeRestrict_surjective)

theorem nine_extra : 2^(attained Model.data 8 tests7 words7 + 7) ≤ full 7 8 := by
  have h := Nat.mul_le_mul (image_lower Model.data 8 tests7 words7) kernel9
  rw [←index_ker,index_mul_card] at h
  rw [pow_add]
  exact h

end Br4.Probes

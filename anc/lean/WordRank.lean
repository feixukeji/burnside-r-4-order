import CyclicKernel
import PlanePell
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Dimensions of the formal word space and the image of its path
readings. The target space of readings is allowed to have infinite dimension. -/
namespace Br4.LV
open Submodule Module
noncomputable section
variable {I D E : Type} [DecidableEq I] [AddCommGroup D] [Module F D] [AddCommGroup E] [Module F E]
set_option maxHeartbeats 950000

lemma rank_null (A : Submodule F D) [Module.Finite F A] (g : D →ₗ[F] E) :
    finrank F (A.map g) + finrank F (A ⊓ LinearMap.ker g : Submodule F D) = finrank F A := by
  have k := LinearMap.finrank_range_add_finrank_ker (g.domRestrict A)
  have e : (LinearMap.ker g).comap A.subtype =
      (A ⊓ LinearMap.ker g : Submodule F D).comap A.subtype := by
    ext v; simp
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,e,
    (comapSubtypeEquivOfLe (inf_le_left : A ⊓ LinearMap.ker g ≤ A)).finrank_eq] at k
  exact k

lemma card_pow (D : Type) [AddCommGroup D] [Module F D] [Module.Finite F D] :
    Nat.card D = 2^finrank F D := by
  rw [Module.natCard_eq_pow_finrank (K:=F),Nat.card_eq_fintype_card,ZMod.card]

omit [DecidableEq I] in
lemma word_set (l : List I) :
    {v : V I | ∃ w, w.Perm l ∧ v=wt w} = {v | v ∈ l.permutations.map wt} := by
  ext z
  simp [List.mem_map,List.mem_permutations,eq_comm]

instance finite_words (l : List I) : Module.Finite F (words l) := by
  rw [words,word_set]
  exact Module.Finite.span_of_finite _ (List.finite_toSet _)

lemma words_bound (l : List I) : finrank F (words l) ≤ l.length.factorial := by
  rw [words,word_set]
  classical
  haveI := (List.finite_toSet (l.permutations.map wt)).fintype
  apply le_trans (finrank_span_le_card _)
  rw [←List.length_permutations,←List.length_map (f:=wt) (as:=l.permutations)]
  have e : {v | v ∈ l.permutations.map wt}.toFinset=(l.permutations.map wt).toFinset := by ext;simp
  rw [e]
  exact List.toFinset_card_le (l.permutations.map wt)

instance finite_Q (l : List I) : Module.Finite F (Q l) := finiteDimensional_of_le (Q_sub _)
instance finite_rel (l : List I) : Module.Finite F (rel l) := finiteDimensional_of_le (rel_words _)
instance finite_plus (l : List I) : Module.Finite F (plus l) := finiteDimensional_of_le (plus_words _)

def colMap (l : List I) : Multiplicative (words l) →* Plane.Vector l where
  toFun w := col l w.toAdd.val
  map_one' := col_zero _
  map_mul' _ _ := col_add _ _ _

lemma onto_span (l : List I) : (colMap l).range = Plane.span l := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩;exact col_mem v.toAdd.property
  · apply Plane.span_le
    intro w p
    exact ⟨Multiplicative.ofAdd ⟨wt w,atom p⟩,col_wt _ _⟩

def output (l : List I) : ((words l).map (path l) : Submodule F (Plane.Panel l → F)) ≃
    Plane.span l where
  toFun z := ⟨fun p => Multiplicative.ofAdd (z.val p),by
    obtain ⟨_,v,h,rfl⟩ := z;exact col_mem h⟩
  invFun y := ⟨fun p => (y.val p).toAdd,by
    have k : y.val ∈ (colMap l).range := (onto_span l).ge y.property
    obtain ⟨w,e⟩ := k
    rw [←e]
    exact ⟨_,w.toAdd.property,rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def imageRank (l : List I) := finrank F ((words l).map (path l))
omit [DecidableEq I] in
lemma split_rank (l : List I) : imageRank l + finrank F (Q l) = finrank F (words l) :=
  rank_null _ _

lemma image_card (l : List I) : Nat.card (Plane.span l)=2^imageRank l := by
  rw [←Nat.card_congr (output l),card_pow];rfl

lemma lower_image {l : List I} (h : l.Nodup) : b (l.length+1) ≤ imageRank l := by
  have k := Plane.span_lower l h
  rw [image_card] at k
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp k

end
end Br4.LV

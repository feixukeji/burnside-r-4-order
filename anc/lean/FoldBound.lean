import Repetition
import FoldRun
import EighthLayer
import Seven

namespace Br4.Eight
open Burnside Subgroup Burnside.Binary
attribute [local irreducible] number words hashIndex echelon folded
set_option exponentiation.threshold 14000
set_option maxHeartbeats 1000000

lemma coverK (S : Subgroup K) (h : ∀ j i, i < number → V j i ∈ S) : S = ⊤ := by
  have all (j : Fin 7) : (foldHom j).range ≤ S := by
    rw [MonoidHom.range_eq_map,Subgroup.map_le_iff_le_comap]
    exact (span _ (h j)).ge
  have le : K ≤ S.map K.subtype := by
    unfold K
    conv_lhs => rw [kernel_eq_span]
    rw [closure_le]
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨j,u,e⟩ := cover_word z hz
    exact ⟨foldHom j u,all j ⟨_,rfl⟩,e⟩
  rw [eq_top_iff]
  intro v _
  obtain ⟨w,hw,e⟩ := le v.property
  exact (show w = v from Subtype.ext e) ▸ hw

/-- An unconditional bound in the group, without assuming independence
of the seven spaces with specified repeated input. -/
theorem repeat_upper : full 7 7 ≤ 2^840 := by
  letI : CommGroup K := { K.toGroup with
    mul_comm := fun a b => Subtype.ext (layer_comm _ _ a.val b.val) }
  let I := {i : Fin number // Model.leading folded.piv i.val = false}
  let f : Fin 7 × I → K := fun z => V z.1 z.2.val.val
  have exp (i) : f i ^ 2 = 1 := by
    rw [pow_two];exact (binaryV i.1).two _
  have gen : closure (Set.range f) = ⊤ := by
    apply coverK
    intro j
    apply Lists.span_free (fold_sound j)
    intro i hi hf
    exact subset_closure ⟨(j,⟨⟨i,hi⟩,hf⟩),rfl⟩
  have card : Nat.card I = 120 := (Lists.free_count folded.piv number).trans fold_passed
  have h := comm_card_bound f exp gen
  rw [Nat.card_prod,Nat.card_fin,card] at h
  exact h

theorem rank7_interval : 2^11891 ≤ Seven.factor 7 ∧ Seven.factor 7 ≤ 2^12131 := by
  rw [Seven.split,show Seven.proper 7 = 11291 by decide,
      show 11891 = 600+11291 by decide,show 12131 = 840+11291 by decide,pow_add,pow_add]
  exact ⟨Nat.mul_le_mul_right _ eighth_lower_seven,Nat.mul_le_mul_right _ repeat_upper⟩

end Br4.Eight

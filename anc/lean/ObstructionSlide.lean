import ObstructionPolynomial

/-! The projection of the local identity is an equality modulo the
ordinary relations and interchanges. Applying the interchange again
shows the new shorter vector belongs to the path kernel. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y z t : I} {w l : List I} {v : V I}
set_option maxHeartbeats 1250000

lemma TwoNew.formula (h : TwoNew x y (w++[t,z])) :
    modify x y z (select (w++[t,z]) (finalPart w t (wt [z]))) + j x y (witness x z t w) ∈
      baseS x y (x::y::(w++[t,z])) := by
  have mz : z ∈ w++[t,z] := by simp
  have mt : t ∈ w++[t,z] := by simp
  have k := (List.nodup_append.mp h.nd).2
  have off : z ∉ w := fun m => k.2 _ m _ (by simp : z ∈ [t,z]) rfl
  have ne : t≠z := by simpa using k.1
  have a := h.apart _ mz
  have b := h.apart _ mt
  have d : Block.Apart x y w := fun i m => h.apart i (List.mem_append_left _ m)
  have p : [x,y,z].Perm [x,z,y] := .cons _ (.swap _ _ _)
  have q : [z,x,y].Perm [x,z,y] := .swap _ _ _
  rw [witness_j h,mod_apply,plug_select h mz (.refl _),plug_select h mz p,
    plug_select h mz q,plug_final _ off ne,plug_final _ off ne,plug_final _ off ne]
  apply separation
  intro f k
  have e := (h.policyS k).modified_identity a.1 a.2 d b.1 b.2
  simp only [eval_select] at e
  rw [map_add,map_add,map_add]
  exact e

theorem TwoNew.obstruction (h : TwoNew x y (w++[t,z])) :
    modify x y z (cubic (w++[t,z])) + j x y (witness x z t w) ∈
      baseS x y (x::y::(w++[t,z])) := by
  have a := h.mod_proper (z:=z) (by simp) (cubic_final h.nd)
  rw [map_add] at a
  have k := Submodule.add_mem _ a h.formula
  rwa [bridge] at k

lemma diff_baseS (p : Pair x y l) (m : v ∈ baseS x y l) : diff x y v ∈ plus l := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp m
  rw [map_add,diff_S hb,add_zero]
  exact p.rel_diff ha

theorem TwoNew.witness_Q (h : TwoNew x y (w++[t,z])) :
    witness x z t w ∈ Q (x::(w++[t,z])) := by
  have g := diff_baseS h.pair h.obstruction
  rw [map_add] at g
  have k := h.mod_plus (z:=z) (by simp) (by simp) (cubic_words _)
  exact h.preimage (witness_mem _ _ _ _) (plus_rel _ ((Submodule.add_mem_iff_right _ k).mp g))

end
end Br4.LV

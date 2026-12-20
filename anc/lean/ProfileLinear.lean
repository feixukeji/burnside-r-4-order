import LayerReading
import ReadBundles

/-! A profile in the group layer is exactly the span of the evaluations of all permutations of its letters. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

def lin (H : Subgroup (Space s i)) : Submodule F (Result s i) where
  carrier := {v | v.toMul ∈ H}
  zero_mem' := H.one_mem
  add_mem' := fun hu hv => H.mul_mem hu hv
  smul_mem' a v m := by
    rcases LV.cases₂ a with rfl|rfl
    · rw [zero_smul]; exact H.one_mem
    · rw [one_smul];exact m

def group (D : Submodule F (Result s i)) : Subgroup (Space s i) where
  carrier := {v | Additive.ofMul v ∈ D}
  one_mem' := D.zero_mem
  mul_mem' := fun hu hv => D.add_mem hu hv
  inv_mem' := fun h => D.neg_mem h

lemma group_lin (H : Subgroup (Space s i)) : group (lin H)=H := rfl
lemma lin_group (D : Submodule F (Result s i)) : lin (group D) = D := rfl
lemma lin_le {H : Subgroup (Space s i)} {D : Submodule F (Result s i)} :
    lin H ≤ D ↔ H ≤ group D := Iff.rfl

lemma card_lin (H : Subgroup (Space s i)) :
    Nat.card H = 2^Module.finrank F (lin H) := by
  haveI : Module.Finite F (lin H) := Module.Finite.of_finite
  exact LV.card_pow ↥(lin H)

lemma letters_read (hi : 2≤ i) (z : FullInput s i) (a : Fin s) (L : List (Fin s))
    (w : inputsList s i z.val = a::L) :
    Fold.value (law s) (evaluate s hi) (letter (x a)) (L.map (letter ∘ x)) =
      Additive.ofMul (generator z) := by
  have len : L.length=i := by
    have t := inputs_len s i z.val;rw [w,List.length_cons] at t;omega
  have k : Marks.act id (x a) (L.map x) = word s i z.val := by
    have q := list_spec s i z.val
    rw [w,evalList] at q
    exact q
  rw [Fold.value,←List.map_map,read_letters,show (letter (x a)).idx=0 from rfl,zero_add,
    List.length_map,len,show (letter (x a)).val=x a from rfl,k]
  change Additive.ofMul (if i=i then output s i (word s i z.val) else 1)=_
  rw [if_pos rfl,output_at ((spans_words s i).mem z.val),eval_generator]

theorem linear_family (hi : 2≤ i) (p : Profile s i) (L : List (Fin s))
    (q : (L : Multiset (Fin s))=p.val) :
    lin (profile p) = Fold.family (law s) (evaluate s hi) (L.map (letter ∘ x)) := by
  apply le_antisymm
  · rw [lin_le,profile,Subgroup.closure_le]
    rintro _ ⟨z,rfl,rfl⟩
    have e := Multiset.coe_eq_coe.mp
      (show (L : Multiset (Fin s))=↑(inputsList s i z.val) from q)
    have n := inputs_len s i z.val
    generalize k : inputsList s i z.val = w at e n
    cases w with
    | nil => simp at n
    | cons a w =>
      have t := (e.symm.map (letter ∘ x))
      rw [List.map_cons,Function.comp_apply] at t
      change Additive.ofMul (generator z) ∈ Fold.family (law s) (evaluate s hi) (L.map (letter ∘ x))
      rw [←letters_read hi z a w k]
      exact Fold.family_mem _ _ t
  apply Fold.family_le
  intro u w t
  have k := List.mem_permutations.mpr t
  rw [←List.map_permutations] at k
  obtain ⟨l,b,h⟩ := List.mem_map.mp k
  obtain ⟨z,r,e⟩ := as_full p l ((Multiset.coe_eq_coe.mpr (List.mem_permutations.mp b)).trans q)
  cases l with
  | nil => contradiction
  | cons a l =>
    rw [List.map_cons,Function.comp_apply,List.cons.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    rw [letters_read hi z _ _ e]
    change generator z ∈ profile p
    exact Subgroup.subset_closure ⟨z,r,rfl⟩

end
end Br4.Polar

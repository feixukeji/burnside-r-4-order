import ProfileLinear

/-! Ordering the occurrences of a profile by multiplicity. The three sets have their original generator labels. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

def rawList {I : Type} (K D R : List I) :=
  (D.flatMap fun x => [x,x]) ++ ((K.flatMap fun x => [x,x,x])++R)

lemma rawList_count {I : Type} (K D R : List I) :
    (rawList K D R : Multiset I) = ↑D+↑D+(↑K+↑K+↑K)+↑R := by
  have m (D : List I) : ((D.flatMap fun x => [x,x]) : Multiset I)=↑D+↑D := by
    induction D with
    | nil => simp
    | cons a D ih =>
      rw [List.flatMap_cons,←Multiset.coe_add,ih,show (↑([a,a] : List I) : Multiset I)=
        ↑([a] : List I)+↑([a] : List I) from rfl,show (↑(a::D) : Multiset I)=↑([a] : List I)+↑D from rfl]
      simp only [add_assoc,add_comm,add_left_comm]
  have n (K : List I) : ((K.flatMap fun x => [x,x,x]) : Multiset I)=↑K+↑K+↑K := by
    induction K with
    | nil => simp
    | cons a K ih =>
      rw [List.flatMap_cons,←Multiset.coe_add,ih,show (↑([a,a,a] : List I) : Multiset I)=
        ↑([a] : List I)+↑([a] : List I)+↑([a] : List I) from rfl,
        show (↑(a::K) : Multiset I)=↑([a] : List I)+↑K from rfl]
      simp only [add_assoc,add_comm,add_left_comm]
  rw [rawList,←Multiset.coe_add,←Multiset.coe_add,m,n,←add_assoc]

lemma rawList_map {I A : Type} [Group A] (f : I → A) (K D R : List I) :
    (rawList K D R).map (letter ∘ f)=Fold.rawSlots (K.map f) (D.map f) (R.map f) := by
  simp only [rawList,Fold.rawSlots,Fold.triple,Fold.double,List.map_append,List.map_flatMap,
    List.flatMap_map,List.map_map,List.map_cons,List.map_nil,Function.comp_apply]

lemma shapes_list {M D : Labels s} (sub : D ⊆ M) :
    (rawList (univ \ M).toList D.toList (M \ D).toList : Multiset (Fin s)) = multiplicities M D := by
  rw [rawList_count,coe_toList,coe_toList,coe_toList,multiplicities]
  have a : (M \ D).val+D.val=M.val := by
    rw [sdiff_val,Multiset.sub_add_cancel (val_le_iff.mpr sub)]
  have b : (univ \ M).val+M.val=univ.val := by
    rw [sdiff_val,Multiset.sub_add_cancel (val_le_iff.mpr (subset_univ _))]
  conv_rhs => rw [←b,←a]
  simp only [add_assoc,add_comm,add_left_comm]

def source (T : Labels s) := T.toList.map Burnside.x
lemma source_len (T : Labels s) : (source T).length=T.card := by simp [source]

lemma raw_profile (hi : 2≤ i) {p : Profile s i} (h : admissible p) :
    lin (profile p) = Fold.family (law s) (evaluate s hi)
      (Fold.rawSlots (source (univ \ ordinary p)) (source (doubles p))
        (source (ordinary p \ doubles p))) := by
  rw [linear_family hi p _ ((shapes_list (doubles_sub p)).trans (recover_profile h)),rawList_map]
  rfl

end
end Br4.Polar

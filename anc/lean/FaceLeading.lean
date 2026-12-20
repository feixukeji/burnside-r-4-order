import FaceDependence

/-! Extract the first repeated degree of the group norms without assuming
that relations in an abelianized normal closure are relations upstairs. -/
namespace Br4.Face.Root
open Burnside LV
noncomputable section
variable {r : ℕ} [NeZero r] {l : W r}
set_option maxHeartbeats 1400000

local instance normalComm : CommGroup (N r) :=
  { (N r).toGroup with mul_comm := fun a b => Subtype.ext (elementary.comm a.property b.property).eq }
local instance normalModule : Module F (Additive (N r)) :=
  AddCommGroup.zmodModule (n:=2) (by
    intro a
    rw [two_smul]
    apply Additive.toMul.injective
    rw [toMul_add,toMul_zero]
    apply Subtype.ext
    change a.toMul.val * a.toMul.val = 1
    rw [←pow_two];exact elementary _ a.toMul.property)

lemma total_zero (L : List (W r)) (z : total L=0) : (L.map col).prod=1 := by
  let f (w : W r) := Additive.ofMul (⟨col w,member w⟩ : N r)
  have a : (L.map f).sum=0 := by
    have b := congrArg (applyTo f) z
    simpa only [total,map_list_sum,List.map_map,Function.comp_def,app_wt,map_zero] using b
  have c (T : List (W r)) : (T.map f).sum.toMul.val = (T.map col).prod := by
    induction T with
    | nil => rfl
    | cons w t ih =>
      rw [List.map_cons,List.sum_cons,toMul_add,Subgroup.coe_mul,ih,List.map_cons,List.prod_cons];rfl
  rw [←c,a];rfl

lemma separate (L : List (W r)) (p : W r → Bool) : (L.map col).prod =
    ((L.filter p).map col).prod * ((L.filter (fun w => !p w)).map col).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have m : ((L.filter p).map col).prod ∈ N r := by
      apply Subgroup.list_prod_mem
      intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact member _
    have e := elementary.comm (member a) m
    by_cases k : p a = true
    · simp [k,ih,_root_.mul_assoc]
    · simp [k,ih,e.left_comm]

omit [NeZero r] in
lemma select_kept (l : W r) (len : l.length+1=r) (L : List (W r)) :
    select l (total (keepRow l L)) = select l (total L) := by
  rw [select_total,select_total,keepRow,List.filter_filter,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro w _
  by_cases h : w.Perm l
  · have a : l.all (fun i => w.contains i) = true :=
      List.all_eq_true.mpr (fun i m => by simpa using h.mem_iff.mpr m)
    rw [a]
    simp [h,show w.length < r+1 by have := h.length_eq;omega]
  simp [h]

omit [NeZero r] in
lemma first_component (len : l.length+1=r) (b : Cut l) :
    select l (total b.lift) = b.first := by
  have a : total (raw b.s b.w b.t) =
      frame b.s b.t (total (Marks.allocated b.w)) := by
    simp only [total,raw,map_list_sum,List.map_map,Function.comp_def,frame_wt]
  rw [Cut.lift,select_kept _ len,a,←select_perm b.order,select_frame,select_total]
  rfl

def excess (a : List (Cut l)) :=
  (a.flatMap Cut.lift).filter fun w => !decide (w.Perm l)

lemma excess_zero (len : l.length+1=r) (avoid : (0:Fin r) ∉ l) (a : List (Cut l))
    (z : (a.map Cut.first).sum=0) : ((excess a).map col).prod=1 := by
  have first (t : List (Cut l)) : select l (total (t.flatMap Cut.lift))=(t.map Cut.first).sum := by
    induction t with
    | nil => simp [total]
    | cons b t ih =>
      rw [List.flatMap_cons,show ∀ s t : List (W r), total (s++t)=total s+total t by
        intros;simp [total],map_add,first_component len,ih,List.map_cons,List.sum_cons]
  have v := (first a).trans z
  rw [select_total] at v
  have k := (separate (a.flatMap Cut.lift) (fun w => decide (w.Perm l))).symm.trans (norm_rows a avoid)
  rw [total_zero _ v,one_mul] at k
  exact k

omit [NeZero r] in
lemma excess_support (nd : l.Nodup) (len : l.length+1=r) {a : List (Cut l)} {w : W r}
    (m : w ∈ excess a) : l ⊆ w ∧ w.length=r := by
  obtain ⟨v,k⟩ := List.mem_filter.mp m
  have n : ¬w.Perm l := by simpa using k
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp v
  obtain ⟨q,hi⟩ := List.mem_filter.mp h
  have sub : l ⊆ w := fun i t => by simpa using List.all_eq_true.mp (List.mem_filter.mp q).2 i t
  have low : l.length < w.length :=
    lt_of_not_ge (fun h => n ((nd.subperm sub).perm_of_length_le h).symm)
  exact ⟨sub,by have := of_decide_eq_true hi;omega⟩

theorem odd_lift (nd : l.Nodup) (len : l.length+1=r) (big : 7≤r) (res : r%4=3)
    (avoid : (0:Fin r) ∉ l) (all : ∀ j, j=0 ∨ j∈l) :
    ∃ a : List (Cut l), (a.map Cut.full).sum = 1 ∧ (a.map Cut.first).sum = 0 ∧
      (∀ w ∈ excess a, l ⊆ w ∧ w.length=r) ∧
      ∃ u ∈ joint (r+1), q (r+1) (dbl u) = q (r+1) ((excess a).map comb).prod := by
  obtain ⟨a,k,t⟩ := odd_cuts nd (by omega) (by omega)
  refine ⟨a,t,k,fun _ m => excess_support nd len m,
    lift_relation (by omega) _ (excess_zero len avoid a k) ?_⟩
  intro w m j
  exact (all j).imp_right (fun h => (excess_support nd len m).1 h)

end
end Br4.Face.Root

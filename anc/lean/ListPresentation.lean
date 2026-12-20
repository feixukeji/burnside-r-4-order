import TestGroup

/-! Exact criterion for relations among lists in every arity. A relation
in the group is equivalent to a relation in every binary coefficient
group satisfying the contextual cubic presentation. -/
namespace Br4.Marks
open Burnside Subgroup
variable {r : ℕ} {A : Type*} [CommGroup A]
abbrev Actors (r : ℕ) := List (Fin r)

def assign (l : Fin r) (F : E (Fin r) A) (i : Fin r) : H (Fin r) A :=
  if i=l then slide F else key i

lemma assign_mark (l : Fin r) (F : E (Fin r) A) (i : Fin r) :
    ∀ v ∈ normalClosure ({assign l F i} : Set _), v^2=1 := by
  let j := if i=l then none else some i
  have sub : normalClosure ({assign l F i} : Set _) ≤ flats j := by
    apply normalClosure_le_normal
    rintro _ (rfl : _ = assign l F i)
    unfold assign j
    split
    · exact slide_flat _
    · exact key_flat _
  exact fun _ h => flat_sq (sub h)

lemma read_act (l : Fin r) (F : E (Fin r) A) (u : E (Fin r) A) (w : Actors r)
    (avoid : l ∉ w) :
    act (assign l F) (slide u) w = slide (shift w u) := by
  induction w generalizing u with
  | nil => rfl
  | cons i w ih =>
    have hi : i ≠ l := fun e => avoid (List.mem_cons.mpr (Or.inl e.symm))
    rw [act_cons,show assign l F i = key i by simp [assign,hi],slide_br,ih _ (fun h => avoid (List.mem_cons_of_mem i h)),
      shift_comp]
    rfl

lemma read_word (l : Fin r) (F : E (Fin r) A) (φ : M r →* H (Fin r) A)
    (gen : ∀ i, φ (b r i) = assign l F i) (w : Actors r) (avoid : l ∉ w) :
    φ (act (b r) (b r l) w) = sliding (shift w F) := by
  rw [act_map,show (⇑φ ∘ b r) = assign l F from funext gen,gen,
      show assign l F l = slide F by simp [assign],read_act l F _ _ avoid]
  rfl

lemma read_relation (l : Fin r) (rows : List (Actors r)) (avoid : ∀ w ∈ rows, l ∉ w)
    (zero : combine (b r) (b r l) rows = 1)
    (F : E (Fin r) A) : (rows.map F.val).prod = 1 := by
  obtain ⟨φ,h⟩ := universal (four _ _) (assign l F) (assign_mark l F)
  have z := congrArg φ zero
  unfold combine at z
  rw [map_list_prod,map_one,List.map_map] at z
  have q : (rows.map (fun w => shift w F)).prod = 1 := by
    apply slide_inj
    rw [map_one,map_list_prod,List.map_map]
    refine Eq.trans (congrArg List.prod (List.map_congr_left ?_)) z
    intro w hw
    exact (read_word l F φ h w (avoid _ hw)).symm
  have e := congrArg (atWord []) q
  rw [map_list_prod,map_one,List.map_map] at e
  refine Eq.trans (congrArg List.prod (List.map_congr_left ?_)) e
  intro w _
  change F.val w = F.val (w++[])
  rw [List.append_nil]

lemma context_general (l : Fin r) (s w t : Actors r) (hw : w.Nodup) :
    context (b r) l s w t = 1 := by
  by_cases fresh : ∀ i ∈ w, i ≠ l ∧ i ∉ s
  · exact marked_cubic l s w t hw fresh
  push Not at fresh
  obtain ⟨i,hi,bad⟩ := fresh
  apply List.prod_eq_one
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  have hit := (shuffle_perm hz).mem_iff.mpr hi
  by_cases eq : i=l
  · subst i
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hit
    rw [act_append,act_append,act_append,act_cons]
    have e := act_mem (act_mem (plane_mem l) (b r) s) (b r) u
    rw [(br_one _ _).mpr ((elementary l).comm e (plane_mem l)),act_one,act_one]
  · apply act_repeat
    intro nd
    exact (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2 _ (bad eq) _ hit rfl

def wrapped (l : Fin r) (w : Actors r) : ↥(plane l) :=
  ⟨_,act_mem (plane_mem l) (b r) w⟩

def listProduct (l : Fin r) (rows : List (Actors r)) := combine x (x l) rows

lemma in_joint (l : Fin r) (rows : List (Actors r))
    (cover : ∀ w ∈ rows, ∀ i : Fin r, i=l ∨ i ∈ w) :
    listProduct l rows ∈ joint r := by
  intro j hj
  let i : Fin r := ⟨j,hj⟩
  have rule (z : Fin r) : Br4.erase r j (x z) = if z=i then 1 else x z := by
    simp [Br4.erase,i,Fin.ext_iff]
  unfold listProduct combine
  rw [map_list_prod,List.map_map]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
  change Br4.erase r j (act x (x l) w) = 1
  by_cases e : l=i
  · rw [act_map,rule,if_pos e,act_one]
  · have hit := (cover w hw i).resolve_left (Ne.symm e)
    rw [act_deleted _ _ _ _ ((rule l).trans (if_neg e)) rule,if_pos hit]

/-- An extended list relation is detected by some binary word test unless
it is already zero in the free exponent-four group. -/
theorem list_test_iff (hr : 2 ≤ r) (l : Fin r) (rows : List (Actors r))
    (avoid : ∀ w ∈ rows, l ∉ w) (cover : ∀ w ∈ rows, ∀ i : Fin r, i=l ∨ i ∈ w) :
    listProduct l rows ∈ L (B r) r ↔
    ∀ (D : Type) [CommGroup D] (f : Actors r → D), Legal f → (rows.map f).prod = 1 := by
  rw [←test_iff hr (in_joint l rows cover)]
  have h : mark r (listProduct l rows) = combine (b r) (b r l) rows := by
    simp only [listProduct,combine,map_list_prod,List.map_map,Function.comp_def,act_map]
    rfl
  rw [h]
  constructor
  · intro D E inst f legal
    exact read_relation l rows avoid D (⟨f,legal⟩ : Br4.Marks.E _ E)
  · intro test
    letI : CommGroup (plane l) := { (plane l).toGroup with
      mul_comm := fun a b => Subtype.ext ((elementary l).comm a.property b.property).eq }
    have legal : Legal (wrapped l) := by
      refine ⟨fun w => ?_,fun w hw => ?_,fun s w t hw => ?_⟩
      · exact Subtype.ext (by
          change (wrapped l w).val * (wrapped l w).val = 1
          rw [←pow_two];exact elementary _ _ (wrapped l w).property)
      · exact Subtype.ext (act_repeat _ _ hw)
      · apply Subtype.ext
        change (plane l).subtype _ = 1
        rw [map_list_prod,List.map_map]
        exact context_general l s w t hw
    have eq := congrArg (plane l).subtype (test _ (wrapped l) legal)
    rw [map_list_prod,map_one,List.map_map] at eq
    exact eq

end Br4.Marks

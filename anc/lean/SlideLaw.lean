import SlideRun
import PolarCube

namespace Br4.Slide
open Burnside Subgroup Graded
variable {A : Type*} [Group A]
set_option maxHeartbeats 800000
abbrev V (A : Type*) [Group A] := ↥((L A 4).map (q 5))
local instance comm : CommGroup (V A) :=
  { ((L A 4).map (q 5)).toGroup with
    mul_comm := by
      rintro ⟨_,u,hu,rfl⟩ ⟨_,v,hv,rfl⟩
      exact Subtype.ext (q_comm (k:=5) hu hv (by decide)).eq }

lemma zero_of_pair {C : Type*} [CommGroup C] (f : W → C) (two : ∀ w, f w * f w = 1)
    (n : ℕ) (l : Row) (ok : paired n l = true) : (l.map f).prod = 1 := by
  induction n generalizing l with
  | zero => cases l <;> first | rfl | contradiction
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons w l =>
      rw [paired] at ok
      split at ok
      · rename_i h
        rw [List.map_cons,List.prod_cons,((List.perm_cons_erase h).map f).prod_eq,
          List.map_cons,List.prod_cons,ih _ ok,mul_one,two]
      · contradiction

def coord (u : A) (f : Fin 5 → A) (w : W) : V A :=
  if h : w.length=4 then
    ⟨q 5 (Marks.act f u w),mem_map_of_mem _ (by
      simpa only [h,Nat.zero_add] using
        Marks.act_weight f w (all_zero u))⟩
  else 1

lemma coord_val (u : A) (f : Fin 5 → A) {w : W} (h : w.length=4) :
    (coord u f w).val = q 5 (Marks.act f u w) := by rw [coord,dif_pos h]

lemma norm (e : ExpFour A) (f : Fin 5 → A) (w t : W)
    (hw : w.Nodup) (no : ∀ i ∈ w, i ≠ 0) (len : w.length + t.length=4)
    (all : ∀ i : Fin 5, i ∈ 0::(w++t)) :
    (((Marks.shuffles w).map (fun z => (z++t).map fold)).map (coord (f 0) f)).prod = 1 := by
  have h := Marks.weighted_cubic e (f ∘ fold) (fun _ => 0) (fun _ => all_zero _)
    (by decide) 0 [] w t hw (fun i hi => ⟨no _ hi,by simp⟩) all
  simp only [Finset.sum_const_zero,Nat.add_zero] at h
  have rel : q 5 (Marks.context (f ∘ fold) 0 [] w t) = 1 := q_kill.mpr h
  rw [Marks.context,map_list_prod,List.map_map] at rel
  apply Subtype.ext
  change ((L A 4).map (q 5)).subtype _ = 1
  rw [map_list_prod,List.map_map,List.map_map]
  refine Eq.trans (congrArg List.prod (List.map_congr_left ?_)) rel
  intro z hz
  have b : ((z++t).map fold).length=4 := by
    rw [List.length_map,List.length_append,(Marks.shuffle_perm hz).length_eq,len]
  change (coord (f 0) f ((z++t).map fold)).val = _
  rw [coord_val _ _ b]
  simp only [Function.comp_apply,List.nil_append,Marks.act,List.foldl_map]
  rfl

lemma slide0 (e : ExpFour A) (u x b c : A) :
    q 5 (bracket (triple x u b) c) = q 5 (triple x (bracket u b) c) := by
  let f (i : Fin 5) := if i=0 then u else if i=1 then b else if i=2 then x else c
  let g := coord (f 0) f
  have two (v : V A) : v*v=1 := by
    obtain ⟨_,z,hz,rfl⟩ := v
    exact Subtype.ext (binary e (L_le_D _ _ hz) (by decide))
  have a : (four.map g).prod = 1 := by
    have z := norm e f [1,2,3,4] [] (by decide) (by decide) rfl (by decide)
    simpa only [List.append_nil] using z
  have h : (three.map g).prod = 1 :=
    norm e f [1,3,2] [4] (by decide) (by decide) rfl (by decide)
  have r := zero_of_pair g (fun _ => two _) 24 rows checked
  rw [rows,List.map_append,List.prod_append,List.map_append,List.prod_append,
    a,h,one_mul,one_mul,List.map_append,List.prod_append] at r
  have same : (first.map g).prod = (last.map g).prod :=
    mul_right_cancel (r.trans (two _).symm)
  have m (z y w : A) : Marks.term u z y w ∈ D A 3 :=
    L_le_D _ _ (show Marks.term u z y w ∈ L A 3 from next_mem (next_mem (br_base _ _) _) _)
  rw [triple,add_left e ((D _ _).mul_mem (m x x b) (m x b x)) (m b x x) (zero c) le_rfl,
    add_left e (m x x b) (m x b x) (zero c) le_rfl,triple,map_mul,map_mul]
  have p := congrArg Subtype.val same
  simp only [first,last,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    coe_mul,g] at p
  have CV (a b c d : Fin 5) := coord_val (f 0) f (w:=[a,b,c,d]) rfl
  simp only [CV,Marks.act,List.foldl_cons,List.foldl_nil] at p
  simp only [mul_assoc]
  exact p

end Br4.Slide

import SpineCuts

/-! The local rule for the four selected positions. The matching
xy | ij contributes when the cut separates x from y. -/
namespace Br4.Compare
open Plane
open Plane.Tone (p t axis)
noncomputable section
variable {I : Type} [DecidableEq I] {x y i j a b c d : I}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def separatedAt (x y a b c d : I) :=
  (x ∈ [a,b] ∧ y ∈ [c,d]) ∨ (y ∈ [a,b] ∧ x ∈ [c,d])
instance sepDec (x y a b c d : I) : Decidable (separatedAt x y a b c d) := by
  unfold separatedAt;infer_instance

def tag (x y i j k : I) : Fin 5 :=
  if k=x then 0 else if k=y then 1 else if k=i then 2 else if k=j then 3 else 4
def side (u : Bool) (a : Fin 5) : Tone :=
  if a=0 then p else if a=1 then t else if a=2 then plane u else if a=3 then plane (!u) else axis

def tint (x y i j : I) (u : Bool) := side u ∘ tag x y i j
def pairVal (a b c d : Fin 5) (u : Bool) :=
  edgeValue (side u a) (side u d) (side u b,side u c)

theorem finite_rule :
    ∀ a b c d : Fin 5, [a,b,c,d].Perm [0,1,2,3] →
      pairVal a b c d false + pairVal a b c d true =
        if separatedAt 0 1 a b c d then 1 else 0 := by decide +kernel

lemma inactive (a b c d : Fin 5) (h : 4 ∈ [a,b,c,d]) (u : Bool) : pairVal a b c d u=0 := by
  have e (r : Tone) : dot (project r) (side u 4) = 0 := by cases r <;> rfl
  have g (r : Tone) : dot (project (side u 4)) r = 0 := by rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h <;> subst_vars <;> simp only [pairVal,edgeValue,e,g,zero_mul,mul_zero]

lemma tag0 (x y i j a : I) : tag x y i j a=0 ↔ a=x := by
  unfold tag;split_ifs <;> simp_all
lemma tag1 (ne : x≠y) (i j a : I) : tag x y i j a=1 ↔ a=y := by
  unfold tag;split_ifs <;> simp_all
lemma tag4 (x y i j a : I) : tag x y i j a=4 ↔ a ∉ [x,y,i,j] := by
  unfold tag;split_ifs <;> simp_all

lemma tags (n : [x,y,i,j].Nodup) : [x,y,i,j].map (tag x y i j) = [0,1,2,3] := by
  simp at n
  simp [tag,Ne.symm n.1.1,Ne.symm n.1.2.1,Ne.symm n.1.2.2,
    Ne.symm n.2.1.1,Ne.symm n.2.1.2,Ne.symm n.2.2]

lemma opposite (ne : x≠y) (i j a b c d : I) :
    separatedAt 0 1 (tag x y i j a) (tag x y i j b) (tag x y i j c) (tag x y i j d) ↔
      separatedAt x y a b c d := by
  have g (r) : (0 : Fin 5)=tag x y i j r ↔ x=r := by rw [eq_comm,tag0,eq_comm]
  have h (r) : (1 : Fin 5)=tag x y i j r ↔ y=r := by rw [eq_comm,tag1 ne,eq_comm]
  simp only [separatedAt,List.mem_cons,List.not_mem_nil,or_false,g,h]

def crossing (x y i j a b c d : I) : LV.F :=
  if [a,b,c,d].Perm [x,y,i,j] ∧ separatedAt x y a b c d then 1 else 0

theorem rule (m : [x,y,i,j].Nodup) (n : [a,b,c,d].Nodup) :
    pairVal (tag x y i j a) (tag x y i j b) (tag x y i j c) (tag x y i j d) false +
    pairVal (tag x y i j a) (tag x y i j b) (tag x y i j c) (tag x y i j d) true =
    crossing x y i j a b c d := by
  by_cases q : [a,b,c,d].Perm [x,y,i,j]
  · have k := q.map (tag x y i j)
    rw [tags m] at k
    have ne : x≠y := fun e => (List.nodup_cons.mp m).1 (by simp [e])
    rw [finite_rule _ _ _ _ k,crossing,if_congr (opposite ne _ _ _ _ _ _)
      (rfl : (1:LV.F)=1) (rfl : (0:LV.F)=0)]
    simp [q]
  · have empty : 4 ∈ [a,b,c,d].map (tag x y i j) := by
      by_contra g
      apply q
      refine (n.subperm ?_).perm_of_length_le le_rfl
      intro r hr
      by_contra e
      exact g (List.mem_map.mpr ⟨r,hr,(tag4 _ _ _ _ _).mpr e⟩)
    rw [inactive _ _ _ _ empty,inactive _ _ _ _ empty,add_zero,crossing,if_neg (by tauto)]

end
end Br4.Compare

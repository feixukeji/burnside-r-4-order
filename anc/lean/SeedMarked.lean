import SeedCyclic
import TestGroup
import FourActors

/-! A consequence in groups with elementary abelian marks. The product
assigned to the squared letter uses two independent marks. -/
namespace Br4.Cyclic
open Burnside Subgroup Marks
variable {G : Type*} [Group G] {A B : Subgroup G} [A.Normal] [B.Normal]
variable {l b u v : G}
set_option maxHeartbeats 1200000

lemma br_in_both (a : G) (hu : u ∈ A) (hv : v ∈ B) (ha : a ∈ A ⊔ B)
    (e : BinaryNormal A) (f : BinaryNormal B) : bracket a (u*v) ∈ A ⊓ B := by
  have left (x : G) (m : x∈A) : bracket x (u*v) ∈ A ⊓ B := by
    refine ⟨bracket_left m _,?_⟩
    rw [br_shear,(br_one _ _).mpr (e.comm m hu),show bracket 1 v=1 by simp [bracket],one_mul,mul_one]
    exact bracket_right _ hv
  have right (x : G) (m : x∈B) : bracket x (u*v) ∈ A ⊓ B := by
    refine ⟨?_,bracket_left m _⟩
    rw [br_shear,(br_one _ _).mpr (f.comm m hv),one_mul]
    exact A.mul_mem (bracket_right x hu) (bracket_left (bracket_right x hu) _)
  obtain ⟨x,m,y,n,rfl⟩ := mem_sup_of_normal_right.mp ha
  rw [br_mul]
  apply Subgroup.mul_mem _ _ (right _ n)
  simpa only [inv_inv] using Subgroup.Normal.conj_mem (inferInstance : (A ⊓ B).Normal)
    _ (left _ m) y⁻¹

lemma act_three {I : Type} [DecidableEq I] (g : I → G) (a : G) (s : List I) (j : I)
    (e : BinaryNormal A) (f : BinaryNormal B) (hu : u∈A) (hv : v∈B)
    (k : g j = u*v) (m : 3 ≤ s.count j) : act g a s=1 := by
  induction s generalizing a with
  | nil => simp at m
  | cons x w ih =>
    by_cases eq : x=j
    · subst x
      rw [List.count_cons_self] at m
      obtain ⟨p,q,r,rfl⟩ := Forms.extract_two j w (by omega)
      rw [act_cons,act_append,act_cons,act_append,act_cons,k]
      have h1 : u*v ∈ A ⊔ B := Subgroup.mul_mem _
        ((show A≤A⊔B from le_sup_left) hu) ((show B≤A⊔B from le_sup_right) hv)
      have h2 := br_in_both _ hu hv (act_mem (bracket_right a h1) g p) e f
      have h3 := act_mem h2 g q
      rw [(br_one _ _).mpr ((e.comm h3.1 hu).mul_right (f.comm h3.2 hv)),act_one]
    exact ih _ (by simpa [List.count_cons,eq] using m)

lemma act_twice {I : Type} [DecidableEq I] (g : I → G) (a : G) (s : List I) (j : I)
    (e : BinaryNormal A) (m : g j∈A) (n : 2 ≤ s.count j) : act g a s=1 := by
  obtain ⟨p,q,r,rfl⟩ := Forms.extract_two j s n
  rw [act_append,act_cons,act_append,act_cons,
    (br_one _ _).mpr (e.comm (act_mem (bracket_right _ m) _ _) m),act_one]

lemma enough (w : List Letter) (ok : admissible w) :
    0∈w ∨ 2≤w.count 1 ∨ 3≤w.count 2 := by
  have eq : (w.filter (fun i => i != 3)).length = w.count 0 + w.count 1 + w.count 2 := by
    have a := ok.1
    clear ok
    induction w with
    | nil => rfl
    | cons i w ih =>
      have h := a i List.mem_cons_self
      have k := ih (fun j m => a j (List.mem_cons_of_mem _ m))
      fin_cases i <;> first | exact (by contradiction) | (simp (config:={decide:=true}) only
        [List.filter_cons,List.count_cons,List.length_cons,if_true,if_false] at *;omega)
  have n := ok.2.2.2.2
  by_cases h : (0:Letter)∈w
  · exact .inl h
  rw [List.count_eq_zero_of_not_mem h] at eq;omega

variable {P Q : Subgroup G} [P.Normal] [Q.Normal]
theorem marked (law : ExpFour G) (e : BinaryNormal A) (f : BinaryNormal B)
    (p : BinaryNormal P) (q : BinaryNormal Q)
    (hl : l∈A) (hb : b∈B) (hu : u∈P) (hv : v∈Q) (d : G) :
    mixed l b (u*v) d=1 := by
  let g := assign l b (u*v) d
  have k := identity law g
  have z : (tails.map (act g (g 0))).prod=1 := by
    apply List.prod_eq_one
    intro a ha
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp ha
    rcases enough _ (k.2 w m) with h|h|h
    · obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp h
      rw [act_append,act_cons,(br_one _ _).mpr
        (e.comm (act_mem (show g 0∈A from hl) g s) (show g 0∈A from hl)),act_one]
    · exact act_twice g (g 0) w 1 f hb h
    exact act_three g (g 0) w 2 p q hu hv rfl h
  have t := k.1.trans z
  change mixed b (u*v) l d * mixed (u*v) l b d * mixed l b (u*v) d=1 at t
  have kill (x y z : G) (h : z^2=1) : mixed x y z d=1 := by
    have r (w : G) : bracket w 1=1 := by simp [bracket]
    have s (w : G) : bracket 1 w=1 := by simp [bracket]
    simp only [mixed,act,h,List.foldl_cons,id_eq,r,s,List.foldl_nil,one_mul]
  rwa [kill _ _ _ (e l hl),kill _ _ _ (f b hb),one_mul,one_mul] at t

end Br4.Cyclic

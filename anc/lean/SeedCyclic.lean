import SeedCyclicProof
import SeedCyclicRun
import SeedDepth

/-! A cyclic identity with six main commutators. The fourth argument
is unrestricted. The other three appear at least five times in each
error term, counted together. -/
namespace Br4.Cyclic
open Burnside Subgroup Finset
variable {G : Type*} [Group G] {r : ℕ} {S : Finset (Fin r)}
set_option maxHeartbeats 1200000
attribute [local irreducible] tails

theorem identity (e : ExpFour G) (f : Letter → G) :
    mixed (f 1) (f 2) (f 0) (f 3) * mixed (f 2) (f 0) (f 1) (f 3) *
      mixed (f 0) (f 1) (f 2) (f 3) = (tails.map (Marks.act f (f 0))).prod ∧
    ∀ w ∈ tails, admissible w :=
  ⟨transfer valid e f,fun w m => of_decide_eq_true (List.all_eq_true.mp shape w m)⟩

def assign (a b c d : G) (j : Letter) := if j=0 then a else if j=1 then b else if j=2 then c else d

lemma depth_act (f : Letter → B r) (w : List Letter)
    (hf : ∀ j ∈ w, j≠3 → f j∈step S 1) {u : B r} {n : ℕ} (hu : u∈step S n) :
    Marks.act f u w ∈ step S (n+(w.filter (fun i => i != 3)).length) := by
  induction w generalizing n u with
  | nil => exact hu
  | cons j w ih =>
    have t (i) (h : i∈w) := hf i (List.mem_cons_of_mem _ h)
    rw [Marks.act_cons,List.filter_cons]
    by_cases e : j=3
    · subst j
      rw [if_neg (by decide)]
      exact ih t (Marks.bracket_left hu _)
    rw [if_pos (by simp [e]),List.length_cons,←Nat.add_assoc,add_right_comm]
    exact ih t (adds hu (hf j List.mem_cons_self e))

variable {a b c : B r}

theorem mixed_step (ha : a∈step S 1) (hb : b∈step S 1) (hc : c∈step S 1) (d : B r) :
    mixed b c a d * mixed c a b d * mixed a b c d ∈ step S 5 := by
  have t := identity (law r) (assign a b c d)
  change mixed (assign a b c d 1) (assign a b c d 2) (assign a b c d 0) (assign a b c d 3) *
    mixed (assign a b c d 2) (assign a b c d 0) (assign a b c d 1) (assign a b c d 3) *
    mixed (assign a b c d 0) (assign a b c d 1) (assign a b c d 2) (assign a b c d 3) ∈ _
  rw [t.1]
  apply Subgroup.list_prod_mem
  intro g h
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨k,_,_,_,p⟩ := t.2 w m
  apply descend (show 5 ≤ 1+(w.filter (fun i => i != 3)).length by omega)
  apply depth_act _ _ _ (show assign a b c d 0∈step S 1 from ha)
  intro j hj ne
  have z := k _ hj
  have y := (show ∀ j : Letter, j.val < 4 → j≠3 → j=0 ∨ j=1 ∨ j=2 by decide) j z ne
  rcases y with rfl|rfl|rfl
  · exact ha
  · exact hb
  exact hc

lemma mixed_three (ha : a∈step S 1) (hb : b∈step S 1) (hc : c∈step S 1) (d : B r) :
    mixed b c a d ∈ step S 3 := by
  have n := Subgroup.pow_mem (step S 1) ha 2
  simp only [mixed,Marks.act,List.foldl_cons,List.foldl_nil,id_eq]
  exact Subgroup.mul_mem _
    (Marks.bracket_left (Marks.bracket_left (adds (Marks.bracket_left (adds hb n) d) hc) d) d)
    (Marks.bracket_left (Marks.bracket_left (adds (adds (Marks.bracket_left hb d) hc) n) d) d)

/-- The cyclic identity after deletion differences, still in the group. -/
theorem mixed_full (ha : a∈step S 1) (hb : b∈step S 1) (hc : c∈step S 1) (d : B r) :
    NextMark.extract r r (mixed b c a d) * NextMark.extract r r (mixed c a b d) *
      NextMark.extract r r (mixed a b c d) ∈ depth S univ 5 := by
  apply full_depth
  · have m := extracted (mixed_step ha hb hc d) r
    have k : project S (NextMark.extract r r (mixed b c a d * mixed c a b d * mixed a b c d))=1 := by
      rw [←MonoidHom.mem_ker,project,QuotientGroup.ker_mk'];exact m
    have x := mixed_three ha hb hc d
    have y := mixed_three hb hc ha d
    have z := mixed_three hc ha hb d
    rw [project_mul (Subgroup.mul_mem _ x y) z,project_mul x y,
      ←map_mul,←map_mul,←MonoidHom.mem_ker,project,QuotientGroup.ker_mk'] at k
    exact k
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (NextMark.land _ _ _) (NextMark.land _ _ _))
    (NextMark.land _ _ _)

end Br4.Cyclic

import FourActors
import ProfileSpaces

/-! Lemma 16 for all multiplicity profiles, as a statement in the
actual support layer modulo the Engel ideal. -/
namespace Br4.Forms
open Burnside Graded Engel
open scoped Classical
variable {A I : Type*} [Group A] [DecidableEq I]

lemma count_lift (f : I → A) (x : I) (l : List I) :
    l.count x ≤ (l.map (letter ∘ f)).count (letter (f x)) := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.map_cons]
    by_cases e : a=x
    · subst a;rw [List.count_cons_self,Function.comp_apply,List.count_cons_self];omega
    · rw [List.count_cons,List.count_cons]
      simp only [beq_iff_eq,if_neg e,add_zero];omega

lemma four_tail (e : ExpFour A) (f : I → A) (u : A) (x : I) (t : List I)
    (h : 4 ≤ t.count x) :
    In A t.length (Marks.act f u t) := by
  have g := four_slots e (f x) (letter u) _ (h.trans (count_lift f x t))
  have len : cost (t.map (letter ∘ f)) = t.length := by
    clear g h
    induction t with
    | nil => rfl
    | cons b l ih => rw [List.map_cons,cost_cons,ih,List.length_cons];simp [letter,add_comm]
  rw [len,show (letter u).idx=0 from rfl,zero_add] at g
  simpa only [letter,Marks.act,List.foldl_map,Function.comp_def] using g

theorem four_comb (e : ExpFour A) (f : I → A) (a x : I) (t : List I)
    (h : 4 ≤ (a::t).count x) :
    In A t.length (Marks.act f (f a) t) := by
  by_cases eq : a=x
  · subst a
    cases t with
    | nil => simp at h
    | cons b t =>
      rw [Marks.act_cons]
      by_cases z : b=x
      · subst b
        rw [show bracket (f x) (f x) = 1 by simp [bracket],Marks.act_one]
        exact .deep (Subgroup.one_mem _)
      · have cnt : 4 ≤ (x::t).count x := by
          rw [List.count_cons_self,List.count_cons] at h
          simp only [beq_iff_eq,if_neg z,add_zero] at h
          rwa [List.count_cons_self]
        have k := four_tail e f (f b) x _ cnt
        rw [Marks.act_cons,List.length_cons] at k
        rw [List.length_cons]
        have s := Marks.act_congr f t (Lists.swap_at e (all_zero (f x)) (all_zero (f b)))
        rw [show 0+0+2+t.length=t.length+1+1 by omega] at s
        exact Slide.ideal_move s k
  · apply four_tail e f _ x
    simpa [List.count_cons,eq] using h

end Br4.Forms

namespace Br4.Polar
open Burnside Subgroup Lists
variable {s i : ℕ}

theorem four_word (z : Inputs s i) (a : Fin s) (h : 4 ≤ (inputsList s i z).count a) :
    Engel.In (B s) i (word s i z) := by
  have len := inputs_len s i z
  rw [←list_spec]
  generalize inputsList s i z = l at *
  cases l with
  | nil => simp at h
  | cons b t =>
    rw [List.length_cons,Nat.succ.injEq] at len
    have g := Forms.four_comb (law s) x b a t h
    rw [len] at g
    simpa only [evalList,List.foldl_map,Marks.act] using g

theorem four_generator (z : FullInput s i) (a : Fin s)
    (h : 4 ≤ (label z).val.count a) : generator z = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  change view s i (raw z) ∈ Engel.portion s i
  refine ⟨⟨_,(raw z).property,rfl⟩,?_⟩
  change 4 ≤ Multiset.count a (↑(inputsList s i z.val) : Multiset (Fin s)) at h
  rw [Multiset.coe_count] at h
  exact ⟨word s i z.val,four_word z.val a h,rfl⟩

theorem four_profile (p : Profile s i) (a : Fin s)
    (h : 4 ≤ p.val.count a) : profile p = ⊥ := by
  rw [eq_bot_iff,profile,closure_le]
  rintro _ ⟨z,rfl,rfl⟩
  exact mem_bot.mpr (four_generator z a h)

end Br4.Polar

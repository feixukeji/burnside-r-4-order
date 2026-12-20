import ScalarFormula
import FirstActor

/-! Expand three positive subwords, first grouping them by the set of
positions that occur. On that set each position has seven possible
nonempty choices of columns. No distinctness hypothesis is used. -/
namespace Br4.Scalar
open Marks
variable {I : Type*}
set_option maxHeartbeats 900000

def seven (i : I) (f : Test I) : Test I := fun a b c =>
  branch i f a b c + (f (i::a) (i::b) c + f (i::a) b (i::c) + f a (i::b) (i::c)) +
  f (i::a) (i::b) (i::c)

def useAll : List I → Test I → F
  | [], f => f [] [] []
  | i::w, f => useAll w (seven i f)

def subwords (w : List I) := [] :: subs w

lemma subwords_cons (i : I) (l : List I) :
    subwords (i::l) = subwords l ++ (subwords l).map (i::·) := by
  simp only [subwords,subs,List.map_cons,List.cons_append,List.append_assoc,List.nil_append]

def original (w : List I) (f : Test I) :=
  ((subwords w).map fun a => ((subwords w).map fun b =>
    ((subwords w).map fun c => f a b c).sum).sum).sum

lemma original_eq (w : List I) (f : List I → F) :
    original w (onto f) = ((allocated w).map f).sum := by
  have pos (a : List I) (ha : a ∈ subs w) : a.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (Cubic.nonempty_sub ha)
  have aux : original w (onto f) = ((subs w).map fun a => ((subs w).map fun b =>
      ((subs w).map fun c => f (a++b++c)).sum).sum).sum := by
    simp only [original,subwords,List.map_cons,List.sum_cons,onto,List.isEmpty_nil,
      Bool.true_or,Bool.or_true,ite_true,List.sum_map_zero,zero_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    simp [pos _ ha,pos _ hb,pos _ hc]
  rw [aux]
  simp only [allocated,concat,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,
    Function.comp_def]
  simp only [List.flatMap_def,List.sum_flatten,List.map_map,Function.comp_def]

lemma subwords_sum (l : List I) (i : I) (f : List I → F) :
    ((subwords (i::l)).map f).sum = ((subwords l).map f).sum +
      ((subwords l).map (fun w => f (i::w))).sum := by
  rw [subwords_cons,List.map_append,List.sum_append,List.map_map]
  rfl

lemma original_cons (i : I) (l : List I) (f : Test I) :
    original (i::l) f = original l f + original l (seven i f) := by
  simp only [original,subwords_sum,seven,branch,List.sum_map_add]
  have regroup (a b c d e f g h : F) : a+b+(c+d)+(e+f+(g+h)) = a+(b+c+e+(d+f+g)+h) := by ac_rfl
  exact regroup _ _ _ _ _ _ _ _

lemma original_zero (w : List I) (f : Test I)
    (h : ∀ l, useAll l f = 0) : original w f = 0 := by
  induction w generalizing f with
  | nil => simpa [original,subwords,subs] using (show f [] [] [] = 0 from h [])
  | cons i l ih =>
    rw [original_cons,ih _ h,ih _ (fun u => h (i::u)),add_zero]

lemma use_add (w : List I) (f g : Test I) :
    useAll w (fun a b c => f a b c + g a b c) = useAll w f + useAll w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons i w ih =>
    rw [useAll,useAll,useAll,←ih]
    apply congrArg (useAll w)
    funext a b c
    simp only [seven,branch]
    ac_rfl

lemma use_zero (w : List I) : useAll w (fun _ _ _ => 0) = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [useAll]
    have e : seven i (fun _ _ _ => 0) = (fun _ _ _ => 0) := by
      funext a b c; simp [seven,branch]
    rw [e,ih]

def Meets (l a b c : List I) :=
  (∀ i, i ∈ l ↔ i ∈ a ∨ i ∈ b ∨ i ∈ c) ∧ l.length ≤ a.length+b.length+c.length

lemma use_congr (l : List I) (f g : Test I) (h : ∀ a b c, Meets l a b c → f a b c = g a b c) :
    useAll l f = useAll l g := by
  induction l generalizing f g with
  | nil => exact h _ _ _ ⟨by simp,le_rfl⟩
  | cons i w ih =>
    rw [useAll,useAll]
    apply ih
    intro a b c ma
    have step (x y z : List I)
        (hx : x=a ∨ x=i::a) (hy : y=b ∨ y=i::b) (hz : z=c ∨ z=i::c)
        (pos : x=i::a ∨ y=i::b ∨ z=i::c) : f x y z = g x y z := by
      apply h
      have eq := ma.1
      have len := ma.2
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
        simp only [Meets,List.mem_cons,eq,List.length_cons] at * <;>
        first | (constructor;intro;tauto;omega) | simp at pos
    simp only [seven,branch]
    rw [step (i::a) b c (by simp) (by simp) (by simp) (by simp),
      step a (i::b) c (by simp) (by simp) (by simp) (by simp),
      step a b (i::c) (by simp) (by simp) (by simp) (by simp),
      step (i::a) (i::b) c (by simp) (by simp) (by simp) (by simp),
      step (i::a) b (i::c) (by simp) (by simp) (by simp) (by simp),
      step a (i::b) (i::c) (by simp) (by simp) (by simp) (by simp),
      step (i::a) (i::b) (i::c) (by simp) (by simp) (by simp) (by simp)]

end Br4.Scalar

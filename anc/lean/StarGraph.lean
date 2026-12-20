import Faces

/-! Relation spaces of unordered pairs as symmetric functions with
zero diagonal. All the arguments below are independent of the group tables. -/
namespace Br4.Star
open Finset
variable {V : Type*} [DecidableEq V]
abbrev Edges (V : Type*) := V → V → ZMod 2

def star (a : V) : Edges V :=
  fun x y => (if x=a then 1 else 0) + (if y=a then 1 else 0)

def permute (w : Edges V) (p : Equiv.Perm V) : Edges V :=
  fun x y => w (p x) (p y)

omit [DecidableEq V] in
lemma triangle_form {w : Edges V} (tri : ∀ x y z, w x y + w y z = w x z)
    (a x y : V) : w x y = w a x + w a y := by
  have h := tri a x y
  rw [←h,←add_assoc,CharTwo.add_self_eq_zero,zero_add]

lemma pair_of_edge {w : Edges V} (tri : ∀ x y z, w x y + w y z = w x z)
    {a b : V} (hab : w a b = 1) :
    w + permute w (Equiv.swap a b) = star a + star b := by
  have zero : w a a = 0 := by
    have h := tri a a a
    rw [CharTwo.add_self_eq_zero] at h
    exact h.symm
  have ne : a ≠ b := by
    intro e
    subst b
    exact zero_ne_one (zero.symm.trans hab)
  have bit (x : V) :
      w a x + w a (Equiv.swap a b x) =
      (if x=a then 1 else 0) + (if x=b then 1 else 0) := by
    by_cases ea : x=a
    · subst x; simp [zero,hab,ne]
    by_cases eb : x=b
    · subst x; simp [zero,hab,ne.symm]
    simp [Equiv.swap_apply_of_ne_of_ne ea eb,ea,eb,CharTwo.add_self_eq_zero]
  funext x y
  simp only [Pi.add_apply,permute,star]
  rw [triangle_form tri a x y,triangle_form tri a (Equiv.swap a b x) (Equiv.swap a b y),
    add_add_add_comm,bit,bit,add_add_add_comm]

lemma move_pair {a b i j : V} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ p : Equiv.Perm V, p i = a ∧ p j = b := by
  let q := Equiv.swap i a
  have qi : q i = a := Equiv.swap_apply_left _ _
  have ne : a ≠ q j := by rw [←qi]; exact q.injective.ne hij
  refine ⟨q.trans (Equiv.swap (q j) b),?_,?_⟩
  · change Equiv.swap (q j) b (q i) = a
    rw [qi,Equiv.swap_apply_of_ne_of_ne ne hab]
  · exact Equiv.swap_apply_left _ _

lemma pair_permuted (p : Equiv.Perm V) (i j : V) :
    permute (star (p i) + star (p j)) p = star i + star j := by
  funext x y
  simp [permute,star]

/-- Proposition 27, last paragraph. Pair differences produce every pair
of stars. Summing over the second endpoint isolates a single star for odd q. -/
theorem all_stars [Fintype V] (odd : Odd (Fintype.card V))
    (R : AddSubgroup (Edges V))
    (inv : ∀ w ∈ R, ∀ p, permute w p ∈ R)
    {w : Edges V} (hw : w ∈ R) (tri : ∀ x y z, w x y + w y z = w x z)
    {a b : V} (hab : w a b = 1) (i : V) : star i ∈ R := by
  have ne : a ≠ b := by
    intro ab
    subst b
    have h := tri a a a
    rw [CharTwo.add_self_eq_zero,hab] at h
    exact zero_ne_one h
  have pair : star a + star b ∈ R := by
    rw [←pair_of_edge tri hab]
    exact R.add_mem hw (inv _ hw _)
  have pairs (j : V) : star i + star j ∈ R := by
    by_cases e : i=j
    · rw [e,show star j + star j = 0 from funext (fun x => funext fun y =>
        CharTwo.add_self_eq_zero (star j x y))]
      exact R.zero_mem
    obtain ⟨p,pi,pj⟩ := move_pair ne e
    rw [←pair_permuted p,pi,pj]
    exact inv _ pair p
  have tot : (∑ j : V, (star i + star j)) ∈ R := R.sum_mem (fun j _ => pairs j)
  have one : (Fintype.card V : ZMod 2) = 1 := by
    obtain ⟨r,hr⟩ := odd
    rw [hr]
    push_cast
    rw [show (2:ZMod 2) = 0 by decide,zero_mul,zero_add]
  have eq : (∑ j : V, (star i + star j)) = star i := by
    funext x y
    simp only [sum_apply,Pi.add_apply,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,one,one_mul]
    simp [star,sum_add_distrib,CharTwo.add_self_eq_zero]
  exact eq ▸ tot

end Br4.Star

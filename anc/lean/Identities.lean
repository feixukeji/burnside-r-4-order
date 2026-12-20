import LawRun

namespace Br4.Laws
open Burnside Burnside.PC Burnside.Seed
attribute [local irreducible] input

variable {A : Type*} [Group A]

/-- The required precision is γ₈. Vanishing only in gr₆ would be insufficient. -/
theorem engel (lawA : ExpFour A) (a b c z : A) :
    bracket (bracket (bracket (bracket (bracket a b) c) z) z) z ∈ L A 7 :=
  engel_of_deep (deep baseData propagated first_column) lawA a b c z

/-- Product is addition in each binary layer. The first line deals with a
degree-two initial square. The other nine lines are the identities for t. -/
theorem short_laws (lawA : ExpFour A) (a b c d : A) :
    bracket (bracket (bracket (bracket (a^2) b) b) b) c ∈ L A 6 ∧
    T a b c [] * T a c b [] ∈ L A 4 ∧
    T a b b [] ∈ L A 4 ∧
    T a b c [] * (T b a c [] * T c a b []) ∈ L A 4 ∧
    T a b c [d] * T d b c [a] ∈ L A 5 ∧
    T a b c [b] * T b c b [a] ∈ L A 5 ∧
    T a b c [a,d] ∈ L A 6 ∧
    T a a c [c,b] ∈ L A 6 ∧
    T a a c [a,b] ∈ L A 6 ∧
    T a a c [b,d] * T a a b [c,d] ∈ L A 6 := by
  let f : Letter → A := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  have h (p : ℕ × PC.Word) (hp : p ∈ relations) :
      lift lawA f (val (vals input.1) p.2) ∈ L A p.1 :=
    map_L _ (accepts_sound baseData (List.all_eq_true.mp valid_laws p hp))
  simp only [relations,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at h
  have l := baseData.letters
  simp only [fold_ok l] at h
  simp only [val_append,map_mul,transfer l, map_comb,
    List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,lift_x,
    val_cons,val_nil,mul_one] at h
  have v0 : vals input.1 0 = x 0 := l.vals 0
  have e0 : f 0 = a := rfl
  have e1 : f 1 = b := rfl
  have e2 : f 2 = c := rfl
  have e3 : f 3 = d := rfl
  simp only [show (0:Letter).val = 0 from rfl,v0,lift_x,e0,e1,e2,e3,mul_assoc] at h
  rw [pow_two]
  simpa using h

end Br4.Laws

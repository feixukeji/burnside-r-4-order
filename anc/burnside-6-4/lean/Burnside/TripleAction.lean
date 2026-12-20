import Burnside.Precision

namespace Burnside.Model
open Binary Cubic
attribute [local irreducible] Binary.bit topBit

abbrev Point (a : ModelData) [Correct a] := Aff (rep a)
def letter (a : ModelData) [Correct a] := Aff.letter (rep a) (xs a)

variable {a : ModelData} [Correct a] {z : State} {u : Point a}

structure Exact (z : State) (u : Point a) : Prop where
  trans : ∀ i, z.m i = (u.m i).val
  actor : z.h = (rep a u.g).val

lemma exact_one (a : ModelData) [Correct a] : Exact initialState (1 : Point a) :=
  ⟨fun _ => rfl,by rw [Aff.one_g,map_one];rfl⟩

lemma pos_action (v : V a) (i : Letter) : (v * rep a (xs a i)).val = v.val ^^^ right a i v.val := by
  rw [rep_x,mul_add,mul_one,mul_X,V.add,rc_val]

lemma neg_action (v : V a) (i : Letter) : (v * rep a (xs a i)⁻¹).val =
    v.val ^^^ right a i v.val ^^^ right a i (right a i v.val) := by
  rw [rep_neg,mul_add,mul_add,mul_one,pow_two,←mul_assoc,mul_X,mul_X,V.add,V.add,rc_val,rc_val,rc_val]

lemma component (a : ModelData) [Correct a] (c i : Letter) :
    ((letter a c).m i).val = if c=i then unit else 0 := by
  unfold letter Aff.letter
  dsimp only
  split <;> rfl

lemma Exact.plus (h : Exact z u) (c : Letter) : Exact (attach a z c false) (u * letter a c) := by
  constructor
  · intro i
    simp only [attach,frozen_store,Bool.false_eq_true,if_false,h.trans]
    rw [Aff.mul_m,V.add,component]
    exact congrArg (· ^^^ _) (pos_action _ _).symm
  · rw [Aff.mul_g,map_mul,show (letter a c).g = xs a c from rfl,pos_action]
    simp only [attach,Bool.false_eq_true,if_false,h.actor]

lemma Exact.minus (h : Exact z u) (c : Letter) : Exact (attach a z c true) (u * (letter a c)⁻¹) := by
  constructor
  · intro i
    simp only [attach,frozen_store,if_true,h.trans]
    rw [Aff.mul_m,Aff.inv_g,Aff.inv_m,V.neg,←add_mul,show (letter a c).g = xs a c from rfl,
        neg_action,V.add,component]
  · rw [Aff.mul_g,map_mul,Aff.inv_g,show (letter a c).g = xs a c from rfl,neg_action]
    simp only [attach,if_true,h.actor]

def triple (a : ModelData) [Correct a] (i j t : Letter) :=
  bracket (bracket (letter a i) (letter a j)) (letter a t)

/-- At manuscript weight n, the translation is read modulo J^(n+p)
and the actor increment modulo J^(n+p+1). -/
structure Approx (n : Nat) (z : State) (u : Point a) : Prop where
  m : ∀ i, Close (n+precision n) (z.m i) (u.m i)
  h : Close (n+precision n+1) z.h (inc (rep a) u.g)

lemma Exact.clip3 (e : Exact z u) : Approx 3
    ⟨frozen (store fun c => clip 5 (z.m c)),clip 6 (z.h ^^^ unit)⟩ u := by
  constructor
  · intro c
    simp only [frozen_store]
    exact (Close.of_eq (u:=u.m c) 5 (e.trans c)).clipped
  · exact ((Close.of_eq (u:=rep a u.g) 6 e.actor).add (Close.refl 6 (1:V a))).clipped

lemma initial_triple (a : ModelData) [Correct a] (i j t : Letter) :
    Approx 3 (signedTriple a i j t) (triple a i j t) := by
  have e := ((((((((((exact_one a).minus j).minus i).plus j).plus i).minus t).minus i).minus j).plus i).plus j).plus t
  have eq : (1 : Point a) * (letter a j)⁻¹ * (letter a i)⁻¹ * letter a j * letter a i *
      (letter a t)⁻¹ * (letter a i)⁻¹ * (letter a j)⁻¹ * letter a i * letter a j * letter a t =
      triple a i j t := by unfold triple bracket;group
  rw [eq] at e
  exact e.clip3

end Burnside.Model

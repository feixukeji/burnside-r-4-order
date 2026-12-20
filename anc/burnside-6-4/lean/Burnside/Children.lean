import Burnside.TripleAction

namespace Burnside.Model
open Binary Cubic
attribute [local irreducible] Binary.bit topBit
variable {a : ModelData} [Correct a] [Stable a]
    {n k : Nat} {z : State} {u : Point a}

lemma prec_step (k : Nat) : precision (k+1) ≤ precision k ∧ precision k ≤ 2 := by
  unfold precision
  split_ifs <;> omega

lemma Approx.step (h : Approx (k+1) z u) (hu : u ∈ L (Point a) k)
    (hk : 2 ≤ k) (c : Letter) :
    Approx (k+2) (child a (k+2) z c) (bracket u (letter a c)) := by
  let p := precision (k+2)
  have hp : p ≤ k := (prec_step (k+2)).2.trans hk
  have le : p ≤ precision (k+1) := (prec_step (k+1)).1
  let V' := bracket u (letter a c)
  let g := right a c z.h ^^^ left a c z.h
  let t := left a c g
  let newH := g ^^^ t ^^^ left a c t
  have H := h.h.down (show k+p+2 ≤ k+1+precision (k+1)+1 by omega)
  have XH := ((H.r c).add (H.l c)).inv c
  have error := Aff.actor_precision (checks a).toConditions.ideal hu (letter a c) p hp
  rw [show (letter a c).g = xs a c from rfl,inc_x] at error
  have actor : Close (k+p+3) newH (inc (rep a) V'.g) := XH.change error
  have s : k+2+precision (k+2) = k+p+2 := by omega
  constructor
  · intro i
    have e := Aff.translation_precision (checks a).toConditions.ideal hu (letter a c) p hp i
    rw [show (letter a c).g = xs a c from rfl,inc_x] at e
    have m := ((h.m i).r c).down (show k+p+2 ≤ k+1+precision (k+1)+1 by omega)
    have f : Close (k+p+2) (if c=i then z.h ^^^ newH else 0)
        ((letter a c).m i * (inc (rep a) u.g + inc (rep a) V'.g)) := by
      change Close _ _ ((if c=i then (1:V a) else 0) * _)
      split
      · rw [one_mul];exact H.add (actor.down (by omega))
      · rw [zero_mul];exact Close.zero _ _
    simp only [child,frozen_store,s]
    exact ((m.add f).change e).clipped
  · simp only [child,s]
    exact actor.clipped

def realize (a : ModelData) [Correct a] [Stable a] := Aff.realize (checks a)

lemma gen_image (a : ModelData) [Correct a] [Stable a] (i : Letter) :
    realize a (x i) = letter a i := Aff.realize_x _ _

def Genuine (a : ModelData) [Correct a] [Stable a] (n : Nat) (z : State) :=
  ∃ b ∈ L (B 6) (n-1), Approx n z (realize a b)

lemma Genuine.first (a : ModelData) [Correct a] [Stable a] (i j t : Letter) :
    Genuine a 3 (signedTriple a i j t) := by
  refine ⟨bracket (bracket (x i) (x j)) (x t),next_mem (br_base _ _) _,?_⟩
  rw [br_map,br_map,gen_image,gen_image,gen_image]
  exact initial_triple _ _ _ _

lemma Genuine.next (h : Genuine a (k+3) z) (c : Letter) :
    Genuine a (k+4) (child a (k+4) z c) := by
  obtain ⟨b,hb,e⟩ := h
  refine ⟨bracket b (x c),next_mem hb _,?_⟩
  rw [br_map,gen_image]
  exact e.step (map_L _ hb) (by omega) c

lemma Genuine.empty (a : ModelData) [Correct a] [Stable a] (n : Nat) :
    Genuine a n idle := by
  refine ⟨1,Subgroup.one_mem _,?_⟩
  rw [map_one]
  constructor
  · exact fun _ => Close.zero _ _
  · rw [Aff.one_g,inc,map_one,CharTwo.add_self_eq_zero]
    exact Close.zero _ _

def Legit (a : ModelData) [Correct a] [Stable a] (n : Nat) (v : Array State) :=
  ∀ z ∈ v, Genuine a n z

lemma valid_children (l : Offers) {v : Array State} (h : Legit a (k+3) v) :
    Legit a (k+4) (generate a l (k+4) v) := by
  intro z hz
  obtain ⟨e,_,rfl⟩ := Array.mem_map.mp hz
  simp only [show k+4 ≠ 3 by omega,if_false]
  apply Genuine.next
  by_cases he : e.2.1 < v.size
  · simp only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem he,Option.getD_some]
    exact h _ (Array.getElem_mem _)
  · simp only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none_iff.mpr (by omega :
      v.size ≤ e.2.1),Option.getD_none]
    exact Genuine.empty _ _

lemma built_size (a : ModelData) (l : Offers) (k : Nat) : (build a l k).size = k+4 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [build,Array.size_push,ih]

theorem valid_build (a : ModelData) [Correct a] [Stable a] (l : Offers) (k : ℕ) :
    ∀ i, 3 ≤ i → i ≤ k+3 → Legit a i (stage (build a l k) i) := by
  induction k with
  | zero =>
    intro i hi h'
    rw [show i=3 by omega]
    change Legit a 3 (generate a l 3 #[])
    intro z hz
    obtain ⟨e,_,rfl⟩ := Array.mem_map.mp hz
    exact Genuine.first _ _ _ _
  | succ k ih =>
    intro i hi h'
    rw [build,stage,Array.getD_eq_getD_getElem?,Array.getElem?_push,built_size]
    by_cases e : i=k+4
    · subst i
      simp only [if_true,Option.getD_some]
      exact valid_children l (ih _ (by omega) le_rfl)
    · rw [if_neg e,←Array.getD_eq_getD_getElem?]
      exact ih i hi (by omega)

end Burnside.Model

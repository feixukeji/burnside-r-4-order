import GradedD

/-! Lemma 11. The degree-three prefix and the square-generated degree
two piece have different cutoffs. We propagate each vanishing by
linearity only in the indicated layer. -/
namespace Br4.Engel
open Burnside Subgroup Graded
variable {A : Type*} [Group A] {i j : ℕ} {u v a b : A}

def cube (u a : A) := Marks.term u a a a
def tail (u : A) (t : List A) := Marks.act id u t

lemma vanishing (s : List A) (u : A) (hu : u ∈ L A (i+1))
    (gen : ∀ z ∈ L A i, ∀ b, q (i+1+s.length+1) (tail (bracket z b) s) = 1) :
    q (i+1+s.length+1) (tail u s) = 1 := by
  refine lc_induct (p:=fun z => q (i+1+s.length+1) (tail z s) = 1) u hu gen ?_ ?_ ?_
  · simp only [tail,Marks.act_one,map_one]
  · intro z y hz hy a b
    unfold tail at *
    rw [Marks.act_mul_mod _ _ hz hy rfl,a,b,one_mul]
  · intro z hz a
    have eq := Marks.act_mul_mod id s hz ((L A _).inv_mem hz) rfl
    unfold tail at a
    rw [mul_inv_cancel,Marks.act_one,map_one,a,one_mul] at eq
    exact eq.symm

lemma deep (e : ExpFour A) (hu : u ∈ L A (i+2)) (x : A) :
    cube u x ∈ L A (i+6) := by
  rw [←q_kill]
  apply vanishing [x,x,x] u hu
  intro z hz b
  apply vanishing [b,x,x,x] z hz
  intro a ha c
  exact q_kill.mpr (down (deep_prefix e ha c b x) (by simp;omega))

lemma deep_general (e : ExpFour A) (hu : u ∈ D A i) (hi : 2 ≤ i) (x : A) :
    cube u x ∈ L A (i+4) := by
  obtain ⟨i,rfl⟩ : ∃ k, i=k+2 := ⟨i-2,by omega⟩
  exact deep (i:=i) e hu x

lemma square_tail_mul (e : ExpFour A) (hu : u ∈ D A 1) (hv : v ∈ D A 1) (x y : A) :
    q 6 (bracket (cube (u*v) x) y) =
      q 6 (bracket (cube u x) y) * q 6 (bracket (cube v x) y) := by
  have eq := add_left (t:=3) e hu hv (zero x) le_rfl
  rw [←map_mul] at eq
  have c := Marks.act_congr id [x,x,y] eq
  have h1 : bracket u x ∈ L A 2 := left_squares e hu (all_zero x)
  have h2 : bracket v x ∈ L A 2 := left_squares e hv (all_zero x)
  have m := Marks.act_mul_mod (n:=6) id [x,x,y] h1 h2 (by simp)
  have h := c.trans m
  simpa only [Marks.act,List.foldl_cons,List.foldl_nil,id_eq,cube,Marks.term] using h

lemma empty_cube (x y : A) : q 6 (bracket (cube 1 x) y) = 1 := by
  have z (b : A) : bracket 1 b = 1 := by simp [bracket]
  simp only [cube,Marks.term,z,map_one]

theorem square_central (e : ExpFour A) (hu : u ∈ D A 1) (x y : A) :
    bracket (cube u x) y ∈ L A 6 := by
  rw [←q_kill]
  induction hu using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨z,rfl⟩ := hz
    rw [q_kill]
    exact (Laws.short_laws e z x y y).1
  | one => exact empty_cube x y
  | mul u v hu hv a b =>
    rw [square_tail_mul e hu hv,a,b,one_mul]
  | inv z hz a =>
    have h := square_tail_mul e hz ((D A 1).inv_mem hz) x y
    rw [mul_inv_cancel,a,one_mul] at h
    exact h.symm.trans (empty_cube x y)

end Br4.Engel

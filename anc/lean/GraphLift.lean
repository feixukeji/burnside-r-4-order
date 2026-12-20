import StarGraph

namespace Br4.Star
open Burnside Subgroup
variable {A : Type*} [CommGroup A] {V : Type*} [DecidableEq V] [Fintype V]

/-- If the lower readings separate every member of a generating list of
involutions, the lower projection has no kernel on the span. -/
lemma separated_cancel (f : V → A) (two : ∀ j, f j ^ 2 = 1)
    (read : A →* Coordinates V 2) (sep : ∀ j, read (f j) = unitVector j)
    {y : A} (hy : y ∈ closure (Set.range f)) (hz : read y = 1) : y = 1 := by
  let w := combine f two
  have left : read.comp w = MonoidHom.id _ := by
    apply units_ext
    intro j
    simp [w,sep]
  have cover : closure (Set.range f) ≤ w.range := by
    rw [closure_le]
    rintro _ ⟨j,rfl⟩
    exact ⟨unitVector j, combine_unit f two j⟩
  obtain ⟨u,hu⟩ := cover hy
  have z : u = 1 := (DFunLike.congr_fun left u).symm.trans ((congrArg read hu).trans hz)
  rw [←hu,z,map_one]

omit [DecidableEq V] [Fintype V] in
def edgeSet (a : V) (F : V → V → A) :=
  {e : A | ∃ i j, i ≠ a ∧ j ≠ a ∧ e = F i j}

/-- The two graphs in Proposition 27 are complete off l and u respectively.
The common edges agree and all triangles sum to zero. The readout is the
lower projection followed by the incidence readings away from the root. -/
theorem glued_cancel (l u v : V) (hvl : v ≠ l) (hvu : v ≠ u)
    (F G : V → V → A) (exp : ∀ a : A, a^2 = 1)
    (left : ∀ i j, i ≠ l → j ≠ l → F i j = F v i * F v j)
    (right : ∀ i j, i ≠ u → j ≠ u → G i j = G v i * G v j)
    (common : ∀ i, i ≠ l → i ≠ u → F v i = G v i)
    (read : A →* Coordinates {i : V // i ≠ v} 2)
    (sep : ∀ i : {i : V // i ≠ v},
      read (if i.val=l then G v i.val else F v i.val) = unitVector i)
    {y : A} (hy : y ∈ closure (edgeSet l F ∪ edgeSet u G)) (hz : read y = 1) :
    y = 1 := by
  let f : {i : V // i ≠ v} → A := fun i => if i.val=l then G v i.val else F v i.val
  let C := closure (Set.range f)
  have fl (i) (hi : i ≠ l) : F v i ∈ C := by
    by_cases e : i=v
    · subst i
      rw [left v v hvl hvl,←pow_two,exp]
      exact one_mem _
    · apply subset_closure
      exact ⟨⟨i,e⟩,if_neg hi⟩
  have gr (i) (hi : i ≠ u) : G v i ∈ C := by
    by_cases e : i=v
    · subst i
      rw [right v v hvu hvu,←pow_two,exp]
      exact one_mem _
    · by_cases il : i=l
      · apply subset_closure
        exact ⟨⟨i,e⟩,if_pos il⟩
      · rw [←common _ il hi]
        exact fl _ il
  have cover : closure (edgeSet l F ∪ edgeSet u G) ≤ C := by
    rw [closure_le]
    rintro _ (⟨i,j,hi,hj,rfl⟩|⟨i,j,hi,hj,rfl⟩)
    · rw [left i j hi hj]
      exact C.mul_mem (fl i hi) (fl j hj)
    · rw [right i j hi hj]
      exact C.mul_mem (gr i hi) (gr j hj)
  exact separated_cancel f (fun j => exp (f j)) read sep (cover hy) hz

end Br4.Star

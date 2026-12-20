import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.Index

/-! The actual verbal quotient, with no restriction to finite images. -/
namespace Burnside
open Subgroup

def ExpFour (G : Type*) [Group G] : Prop := ∀ g : G, g ^ 4 = 1

def rels (d : ℕ) : Set (FreeGroup (Fin d)) := Set.range (fun w => w ^ 4)

abbrev B (d : ℕ) := PresentedGroup (rels d)
def x {d : ℕ} : Fin d → B d := PresentedGroup.of

theorem law (d : ℕ) : ExpFour (B d) := by
  intro g
  obtain ⟨u, rfl⟩ := PresentedGroup.mk_surjective (rels d) g
  rw [← map_pow]
  exact PresentedGroup.one_of_mem ⟨u, rfl⟩

theorem generated (d : ℕ) : closure (Set.range (x (d := d))) = ⊤ :=
  PresentedGroup.closure_range_of _

variable {d : ℕ} {G : Type*} [Group G]

def lift (h : ExpFour G) (f : Fin d → G) : B d →* G :=
  PresentedGroup.toGroup (f := f) (by
    rintro _ ⟨w,rfl⟩
    rw [map_pow, h])

@[simp]
lemma lift_x (h : ExpFour G) (f : Fin d → G) (i : Fin d) : lift h f (x i) = f i :=
  PresentedGroup.toGroup.of _

theorem unique (h : ExpFour G) (f : Fin d → G) (φ : B d →* G)
    (hx : ∀ i, φ (x i) = f i) : φ = lift h f := by
  apply PresentedGroup.ext
  intro i
  exact (hx i).trans (lift_x h f i).symm

theorem onto (h : ExpFour G) (f : Fin d → G) (gen : closure (Set.range f) = ⊤) :
    Function.Surjective (lift h f) := by
  apply MonoidHom.range_eq_top.mp
  rw [eq_top_iff, ← gen]
  apply (closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨x i, lift_x h f i⟩

def subst (f : Fin d → B d) : B d →* B d := lift (law d) f

@[simp]
theorem subst_x (f : Fin d → B d) (i : Fin d) : subst f (x i) = f i :=
  lift_x _ _ _

theorem twoGroup (d : ℕ) : IsPGroup 2 (B d) := by
  intro g
  exact ⟨2, law d g⟩
end Burnside


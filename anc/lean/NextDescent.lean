import OneMore

/-! The complete obstruction to descent from n+1 marks is the
polarization of the next weight. -/
namespace Br4.NextMark
open Burnside Subgroup Finset Lists
noncomputable section
variable {s i r : ℕ} {H : Type*} [CommGroup H]
set_option maxHeartbeats 1100000

lemma keep_agrees {u : B r} (h : u ∈ L (B r) i) (k : ℕ) :
    (keep r i k (projectLayer _ _ ⟨u,h⟩)).val = q (i+1) (extract r k u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have eq : keep r i k (projectLayer _ _ ⟨u,h⟩) =
        projectLayer _ _ ⟨extract r k u,preserve k h⟩ := Subtype.ext ih
    rw [keep,MonoidHom.comp_apply,eq,extract,map_mul,map_inv]
    rfl

def expand (hi : 1 ≤ i) (p : Fin (i+2) → Fin s) :
    ↥(L (B s) i) →* Marks.multilinear (i+2) :=
  (extra i hi).comp (((Polar.expand p).restrict (L (B s) i)).codRestrict
    _ (fun u => map_L (Polar.expand p) u.property))

lemma on_next (hi : 1 ≤ i) (p : Fin (i+2) → Fin s) {u : B s} (m : u ∈ L (B s) (i+1)) :
    expand hi p ⟨u,down m (Nat.le_succ i)⟩ =
    Polar.polar p (projectLayer s (i+1) ⟨u,m⟩) := by
  apply Subtype.ext;apply Subtype.ext
  exact (keep_agrees (map_L (Polar.expand p) m) (i+2)).symm

def kills (p : Fin (i+2) → Fin s) (ψ : Marks.multilinear (i+2) →* H) : Prop :=
  ∀ z : Inputs s (i+1), ψ (Polar.polar p (entry s (i+1) z)) = 1

lemma all_next {p : Fin (i+2) → Fin s} {ψ : Marks.multilinear (i+2) →* H}
    (h : kills p ψ) (v : layer s (i+1)) : ψ (Polar.polar p v) = 1 := by
  have sub : (⊤ : Subgroup (layer s (i+1))) ≤ (ψ.comp (Polar.polar p)).ker := by
    rw [←generates,closure_le]
    rintro _ ⟨z,rfl⟩
    exact MonoidHom.mem_ker.mpr (h z)
  exact MonoidHom.mem_ker.mp (sub (mem_top v))

theorem criterion (hi : 1 ≤ i) (p : Fin (i+2) → Fin s) (ψ : Marks.multilinear (i+2) →* H) :
    (projectLayer s i).ker ≤ (ψ.comp (expand hi p)).ker ↔ kills p ψ := by
  constructor
  · intro sub z
    have h := (spans_words s (i+1)).mem z
    let u : L (B s) i := ⟨_,down h (Nat.le_succ _)⟩
    have k : u ∈ (projectLayer s i).ker := MonoidHom.mem_ker.mpr (Subtype.ext (q_kill.mpr h))
    have e := MonoidHom.mem_ker.mp (sub k)
    rw [MonoidHom.comp_apply,show expand hi p u = _ from on_next hi p h] at e
    exact e
  · intro h u m
    have k : u.val ∈ L (B s) (i+1) :=
      q_kill.mp (congrArg Subtype.val (MonoidHom.mem_ker.mp m))
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,show expand hi p u = _ from on_next hi p k]
    exact all_next h _

def descend (hi : 1 ≤ i) {p : Fin (i+2) → Fin s} {ψ : Marks.multilinear (i+2) →* H}
    (h : kills p ψ) : layer s i →* H :=
  (projectLayer s i).liftOfRightInverse (Function.surjInv (project_onto s i))
    (Function.rightInverse_surjInv _) ⟨ψ.comp (expand hi p),(criterion hi p ψ).mpr h⟩

theorem evaluate (hi : 1 ≤ i) {p : Fin (i+2) → Fin s} {ψ : Marks.multilinear (i+2) →* H}
    (h : kills p ψ) (u : L (B s) i) :
    descend hi h (projectLayer s i u) = ψ (component (i+1) (Polar.expand p u.val)) :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u

end
end Br4.NextMark

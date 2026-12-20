import FaceWeights
import EngelProjection

/-! A relation on full support can be specialized before passing to the target
layer. The correction is lifted inside the joint deletion kernel. -/
namespace Br4.Face
open Burnside Forms Engel Subgroup
noncomputable section
variable {A : Type} [Group A] {r n : ℕ}
set_option maxHeartbeats 1000000

def good (e : ExpFour A) (p : Fin r → Slot A) (n : ℕ) : Subgroup (B r) :=
  joint r ⊓ (ideal A (n + extra p)).comap (sub e p)

def lifted (e : ExpFour A) (p : Fin r → Slot A) (n : ℕ) : Subgroup (B r) :=
  (((((good e p n).map (q (n+1))).comap (layer r n).subtype).comap
    (keep r n r)).map (layer r n).subtype).comap (q (n+1))

lemma lift_basic (e : ExpFour A) (p : Fin r → Slot A) (hn : 5 ≤ n) (a b c : Fin r) :
    covered (lifted e p n) n 3 (basic a b c) := by
  intro t eq
  have h := item_mem a b c t
  rw [eq] at h
  let v : layer r n := ⟨_,mem_map_of_mem _ h⟩
  refine ⟨v,?_,rfl⟩
  change (keep r n r v).val ∈ (good e p n).map (q (n+1))
  rw [project_item a b c t eq v rfl r le_rfl]
  split
  · rename_i all
    have cover (i : Fin r) := all i i.isLt
    refine ⟨item a b c t,⟨?_,?_⟩,rfl⟩
    · intro j hj
      exact (erased_item a b c t ⟨j,hj⟩).trans (if_pos (cover _))
    · have k := item_sub e p a b c t (by rintro rfl;simp at eq;omega) cover
      rw [eq] at k
      exact k
  exact one_mem _

lemma lift_all (e : ExpFour A) (p : Fin r → Slot A) (hn : 5 ≤ n) :
    ideal (B r) n ≤ lifted e p n := by
  have le : L (B r) (n+1) ≤ lifted e p n := by
    intro z hz
    rw [lifted,mem_comap,q_kill.mpr hz]
    exact one_mem _
  intro g hg
  exact Engel.span (by omega) le (lift_basic e p hn) (by intro eq;omega)
    (show In (B r) n g from hg) [] rfl

/-- Equality modulo the Engel ideal suffices, even when several generators
are mapped to squares at once. -/
theorem specialize (e : ExpFour A) (p : Fin r → Slot A) (hn : 5 ≤ n) {g : B r}
    (hg : g ∈ joint r) (m : g ∈ L (B r) n)
    (z : q (n+1) g ∈ (ideal (B r) n).map (q (n+1))) :
    In A (n + extra p) (sub e p g) := by
  obtain ⟨u,hu,eq⟩ := z
  obtain ⟨v,hv,h⟩ := lift_all e p hn hu
  have he : v.val = q (n+1) g := h.trans eq
  have killedV : v ∈ killed r n r := by
    have k : v = ⟨_,mem_map_of_mem _ m⟩ := Subtype.ext he
    rw [k]
    intro j hj
    apply Subtype.ext
    change q (n+1) (Br4.erase r j g) = 1
    rw [hg j hj,map_one]
  change (keep r n r v).val ∈ (good e p n).map (q (n+1)) at hv
  rw [keep_fixed _ _ _ v killedV,he] at hv
  obtain ⟨a,⟨aj,am⟩,ae⟩ := hv
  have d := weight e p ((joint r).mul_mem ((joint r).inv_mem aj) hg) (q_eq.mp ae)
  rw [show n+1+extra p=n+extra p+1 by omega] at d
  have b : In A (n+extra p) (sub e p a) := am
  simpa only [←map_mul,mul_inv_cancel_left] using b.mul (.deep d)

end
end Br4.Face

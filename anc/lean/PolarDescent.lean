import PolarBlocks
import Theorem14

/-! Polarization kills the entire Engel ideal before any further
projection to color tests. This follows by functoriality and the
support bound of Proposition 12. -/
namespace Br4.Polar
open Burnside Subgroup
variable {s t n i : ℕ}

lemma mapped_D (f : B s →* B t) {x : B s} (h : x ∈ D (B s) i) : f x ∈ D (B t) i := by
  rcases i with _|_|i
  · exact mem_top _
  · induction h using Subgroup.closure_induction with
    | mem x h =>
      obtain ⟨x,rfl⟩ := h
      rw [map_pow];exact square_mem _
    | one => rw [map_one];exact one_mem _
    | mul _ _ _ _ a b => rw [map_mul];exact (D _ _).mul_mem a b
    | inv _ _ a => rw [map_inv];exact (D _ _).inv_mem a
  · exact map_L (i:=i+2) f h

theorem mapped_R (f : B s →* B t) {x : B s} (h : Engel.In (B s) i x) :
    Engel.In (B t) i (f x) := by
  induction h with
  | deep h => exact .deep (mapped_D f h)
  | first a b =>
    simp only [Engel.cube,Marks.term,br_map];exact .first _ _
  | second h b =>
    simp only [Engel.cube,Marks.term,br_map];exact .second (mapped_D f h) _
  | mul _ _ p q => rw [map_mul];exact .mul p q
  | inv _ p => rw [map_inv];exact .inv p
  | adj _ b p => rw [br_map];exact .adj p (mapped_D f b)

abbrev R (s i : ℕ) := (Engel.ideal (B s) i).map (q (i+1))

lemma induce_R (f : B s →* B t) (v : layer s i) (hv : v.val ∈ R s i) :
    (induce i f v).val ∈ R t i := by
  obtain ⟨w,h,e⟩ := hv
  have eq : v.val = q (i+1) w := e.symm
  let F := QuotientGroup.map (L (B s) (i+1)) (L (B t) (i+1)) f (fun _ h => map_L f h)
  change F v.val ∈ _
  rw [eq]
  exact mem_map_of_mem _ (show f w ∈ Engel.ideal _ _ from mapped_R f h)

lemma project_R (v : layer s i) (hv : v.val ∈ R s i) (k : ℕ) :
    (keep s i k v).val ∈ R s i := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    rw [keep,MonoidHom.comp_apply]
    exact (R _ _).mul_mem ih ((R _ _).inv_mem (induce_R (Br4.erase s k) _ ih))

theorem annihilate (hi : 4 ≤ i) (p : Fin (i+1) → Fin s)
    (v : layer s i) (hv : v.val ∈ R s i) : polar p v = 1 := by
  have m : (polar p v).val.val ∈ Engel.portion (i+1) i :=
    ⟨⟨_,(polar p v).property,rfl⟩,project_R _ (induce_R (expand p) v hv) (i+1)⟩
  rw [Engel.outside _ _ (by omega) (by omega) (by omega),mem_bot] at m
  exact Subtype.ext (Subtype.ext m)

abbrev K (s i : ℕ) := killed s i s
def view (s i : ℕ) := (layer s i).subtype.comp (K s i).subtype
def relations (s i : ℕ) := (Engel.portion s i).comap (view s i)

instance normal (s i : ℕ) : (relations s i).Normal where
  conj_mem u hu v := by
    have e : v*u=u*v := Subtype.ext (layer_comm _ _ v.val u.val)
    rwa [e,mul_assoc,mul_inv_cancel,mul_one]

abbrev Space (s i : ℕ) := K s i ⧸ relations s i
abbrev project (s i : ℕ) := QuotientGroup.mk' (relations s i)

theorem cardinal (s i : ℕ) : Nat.card (Space s i) = Engel.reduced s i := by
  rw [←index_eq_card,relations,index_comap,view,MonoidHom.range_comp,subtype_range]
  rfl

/-- An explicit homomorphism on the support component of L/R. -/
def onQuotient (hi : 4 ≤ i) (p : Fin (i+1) → Fin s) : Space s i →* Marks.multilinear (i+1) :=
  QuotientGroup.lift (relations s i) ((polar p).restrict (K s i)) (by
    intro v hv
    rw [MonoidHom.mem_ker]
    exact annihilate hi p v.val (show view s i v ∈ Engel.portion s i from hv).2)

end Br4.Polar

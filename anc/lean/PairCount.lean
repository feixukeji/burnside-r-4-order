import TripleLift

/-! Lower recurrence by comparing the image and kernel of D inside
a subgroup containing the split and the three-term representatives. -/
namespace Br4.Plane
open Subgroup
noncomputable section
variable {G H : Type} [CommGroup G] [CommGroup H]
variable {I : Type} [DecidableEq I] {x y : I} {l : List I}
set_option maxHeartbeats 1000000

lemma rank_null (A : Subgroup G) (f : G →* H) :
    Nat.card (f.ker ⊓ A : Subgroup G) * Nat.card (A.map f) = Nat.card A := by
  simpa only [relIndex_bot_left,relIndex_ker,bot_inf_eq] using
    relIndex_inf_mul_relIndex (⊥ : Subgroup G) f.ker A

lemma finite_sub {A B : Subgroup G} [Finite B] (h : A ≤ B) : Finite A :=
  Finite.of_injective _ (inclusion_injective h)

lemma finite_im (A : Subgroup G) [Finite A] (f : G →* H) : Finite (A.map f) :=
  Finite.of_surjective _ (f.subgroupMap_surjective A)

lemma compare {A : Subgroup G} [Finite A] {B : Subgroup H} {f : G →* H} (m : B ≤ A.map f) :
    Nat.card B ≤ Nat.card A := by
  haveI := finite_im A f
  exact (card_le_of_le m).trans (Nat.le_of_dvd Nat.card_pos (card_map_dvd A f))

lemma proper_double {A B : Subgroup G} [Finite B] (m : A < B) :
    Nat.card A * 2 ≤ Nat.card B := by
  have k : Nat.card A * A.relIndex B = Nat.card B := by
    simpa only [relIndex_bot_left] using relIndex_mul_relIndex ⊥ A B (bot_le : (⊥ : Subgroup G) ≤ A) m.le
  have z : 0 < Nat.card A * A.relIndex B := by rw [k];exact Nat.card_pos
  have i : A.relIndex B ≠ 1 := mt relIndex_eq_one.mp m.not_ge
  exact (Nat.mul_le_mul_left _ (show 2 ≤ A.relIndex B by
    have g := Nat.pos_of_mul_pos_left z
    omega)).trans_eq k

variable (h : Fresh x y l)

structure Lifts (h : Fresh x y l) (A : Subgroup (Vector (x::y::l))) : Prop where
  sub : A ≤ span (x::y::l)
  diff : (span (x::y::l)).map h.D ≤ A
  adjacent : ∀ a b, (a++b).Perm l → column _ (a++x::y::b) ∈ A
  triple : ∀ a z, (a++[z]).Perm l → U _ a x y z ∈ A

variable {h} {A : Subgroup (Vector (x::y::l))}

lemma Lifts.split (s : Lifts h A) :
    span (x::l) ≤ (A.map h.D).map h.retrieve := by
  apply span_le
  intro w q
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr List.mem_cons_self)
  have p := (List.perm_middle.symm.trans q).cons_inv
  exact ⟨_,⟨_,s.adjacent a b p,rfl⟩,h.retrieve_col p⟩

lemma Lifts.rest (s : Lifts h A) (ne : l ≠ []) :
    span l ≤ (h.D.ker ⊓ A : Subgroup _).map h.trace := by
  apply span_le
  intro w q
  induction w using List.reverseRecOn with
  | nil => exact (ne (List.perm_nil.mp q.symm)).elim
  | append_singleton a z _ =>
    exact ⟨_,⟨MonoidHom.mem_ker.mpr (h.D_U q),s.triple a z q⟩,h.trace_U q⟩

lemma Lifts.zero (s : Lifts h A) :
    (span (x::y::l)).map h.D ≤ h.trace.ker ⊓ (h.D.ker ⊓ A : Subgroup _) := by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨h.trace_D hv,MonoidHom.mem_ker.mpr (h.D_sq v),s.diff ⟨v,hv,rfl⟩⟩

theorem Lifts.count (s : Lifts h A) (ne : l ≠ []) :
    Nat.card (span l) * Nat.card ((span (x::y::l)).map h.D) * Nat.card (A.map h.D) ≤
      Nat.card A := by
  haveI := finite_sub s.sub
  haveI := finite_sub (inf_le_right : (h.D.ker ⊓ A : Subgroup _) ≤ A)
  haveI := finite_sub (inf_le_right : (h.trace.ker ⊓ (h.D.ker ⊓ A) : Subgroup _) ≤ h.D.ker ⊓ A)
  haveI := finite_im (h.D.ker ⊓ A) h.trace
  have g := Nat.mul_le_mul (card_le_of_le s.zero) (card_le_of_le (s.rest ne))
  rw [rank_null,mul_comm] at g
  exact (Nat.mul_le_mul_right _ g).trans_eq (rank_null A h.D)

theorem Lifts.smaller (s : Lifts h A) : Nat.card (span (x::l)) ≤ Nat.card (A.map h.D) := by
  haveI := finite_sub s.sub
  haveI := finite_im A h.D
  exact compare s.split

theorem Fresh.base_bound (h : Fresh x y l) (ne : l ≠ []) :
    Nat.card (span l) * Nat.card (span (x::l)) * Nat.card (span (x::l)) ≤
      Nat.card (span (x::y::l)) := by
  have s : Lifts h (span (x::y::l)) :=
    ⟨le_rfl,by rintro _ ⟨v,hv,rfl⟩;exact h.D_mem hv,
      fun _ _ q => word_of (insert_pair x y q),fun _ _ q => U_mem q x y⟩
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ s.smaller) s.smaller).trans (s.count ne)

end
end Br4.Plane

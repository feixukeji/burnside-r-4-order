import RepeatLayout

/-! The lift uses three coset representatives for each triple. Applying the product of the designated double differences gives exactly the full six-term operations. -/
namespace Br4.LV
open Submodule Triples
noncomputable section
variable {I : Type} [DecidableEq I] {l w s t : List I} {x y z : I} {v : V I}
set_option maxHeartbeats 1100000

variable {p : Blocks I} {a b c : I}

def unfoldAll : Blocks I → End I
  | [] => LinearMap.id
  | (a,b,c)::p => (lifted a b c).comp (unfoldAll p)

def sumAll : Blocks I → End I
  | [] => LinearMap.id
  | (a,b,c)::p => (complete a b c).comp (sumAll p)

omit [DecidableEq I] in
lemma wide_two (a c : I) (p : Blocks I) (l : List I) :
    (wide p (a::c::l)).Perm (a::c::wide p l) :=
  Plane.insert_pair _ _ (List.Perm.refl (_++l))
omit [DecidableEq I] in
lemma narrow_two (a c : I) (p : Blocks I) (l : List I) :
    (narrow p (a::c::l)).Perm (a::c::narrow p l) := by
  rw [narrow_layout,narrow_layout]
  exact Plane.insert_pair _ _ (List.Perm.refl (_++l))

omit [DecidableEq I] in
lemma wide_omit (h : (wide ((a,b,c)::p) l).Nodup) :
    (wide p (a::c::l)).Nodup := (wide_two a c p l).nodup_iff.mpr (wide_third h).ins.nd

omit [DecidableEq I] in
lemma wide_perm (p : Blocks I) (a b c : I) (l : List I) :
    (b::a::c::wide p l).Perm (wide ((a,b,c)::p) l) := .swap _ _ _

lemma chain_mem (h : (wide p l).Nodup) (m : v∈words (narrow p l)) :
    unfoldAll p v ∈ words (wide p l) ∧ sumAll p v ∈ words (wide p l) := by
  induction p generalizing l with
  | nil => exact ⟨m,m⟩
  | cons i p ih =>
    rcases i with ⟨a,b,c⟩
    have g := ih (wide_omit h) ((words_perm (narrow_two a c p _)).ge m)
    rw [words_perm (wide_two a c p _)] at g
    rw [unfoldAll,sumAll,LinearMap.comp_apply,LinearMap.comp_apply,←words_perm (wide_perm p a b c l)]
    exact ⟨(wide_third h).lift_words g.1,(wide_third h).all_words g.2⟩

theorem all_difference (h : (wide p l).Nodup) (v : V I) :
    differences (copies p) (unfoldAll p v)=sumAll p v := by
  induction p generalizing l with
  | nil => rfl
  | cons i p ih =>
    rcases i with ⟨a,b,c⟩
    have eq (r : V I) : diff a b (lifted a b c r)=complete a b c r := by
      rw [lifted,complete,sym,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply]
    rw [show copies ((a,b,c)::p)=(a,b)::copies p from rfl,unfoldAll,sumAll,
      LinearMap.comp_apply,LinearMap.comp_apply,differences_cons,eq,
      differences_complete (fun _ _ k => remote_copies h k),ih (wide_omit h)]

lemma chain_pair (h : (wide ((a,b,c)::p) l).Nodup) (m : v ∈ words (narrow ((a,b,c)::p) l)) :
    sumAll p v ∈ words (a::c::wide p l) := by
  rw [←words_perm (wide_two a c p l)]
  exact (chain_mem (wide_omit h) ((words_perm (narrow_two a c p l)).ge m)).2

end
end Br4.LV

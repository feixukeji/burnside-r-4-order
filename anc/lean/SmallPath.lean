import WordRank

/-! The three smallest nonempty lists. With three actors the
six-term relation is nonzero in the formal vector space and uses
the only available dimension in the kernel. -/
namespace Br4.LV
open Submodule Module
noncomputable section
variable {I : Type} [DecidableEq I] {l : List I}
set_option maxHeartbeats 1000000

lemma three_rel (nd : l.Nodup) (len : l.length=3) : rel l ≠ ⊥ := by
  match l with
  | [a,b,c] =>
    have e := row_three [] [] nd
    rw [full_row] at e
    intro h
    have m := cubic_mem (List.Perm.refl [a,b,c])
    rw [h,mem_bot,e] at m
    have g := DFunLike.congr_fun m [a,b,c]
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,not_false_eq_true,
      and_true] at nd
    simp [wt,nd.1.1,nd.1.2,nd.2.1] at g
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

theorem small_Q (nd : l.Nodup) (lo : 1 ≤ l.length) (hi : l.length ≤ 3) : Q l = rel l := by
  symm
  apply eq_of_le_of_finrank_eq (rel_Q nd)
  refine le_antisymm (finrank_mono (rel_Q nd)) ?_
  have a := split_rank l
  have b := words_bound l
  have c := lower_image nd
  interval_cases h : l.length
  · change _ ≤ 1 at b
    change 1 ≤ _ at c
    omega
  · change _ ≤ 2 at b
    rw [show Br4.b (2+1)=2 by decide] at c
    omega
  · have z : finrank F (rel l) ≠ 0 := mt Submodule.finrank_eq_zero.mp (three_rel nd h)
    change _ ≤ 6 at b
    rw [show Br4.b (3+1)=5 by decide] at c
    omega

lemma frame_outer (m : u ∈ rel l) (z : I) :
    frame [z] [] u ∈ plus (z::l) ∧ frame [] [z] u ∈ plus (z::l) := by
  have a := prop_plus _ (frame_rel m [z] [] (by simp))
  have b := prop_plus _ (frame_rel m [] [z] (by simp))
  rw [List.append_nil,List.singleton_append] at a
  rw [List.nil_append,plus_perm (List.perm_append_singleton z l)] at b
  exact ⟨a,b⟩

def Kills (l : List I) :=
  ∀ z, z ∉ l → ∀ v ∈ Q l, frame [z] [] v ∈ rel (z::l) ∧ frame [] [z] v ∈ rel (z::l) ∧
    ∀ i ∈ l, phi i z v ∈ rel (z::l)

def Fixed (l : List I) := ∀ x y, Pair x y l → ∀ u ∈ Q l, diff x y u ∈ rel l

structure Stable (l : List I) : Prop where
  joined : InJ l
  cyclic : Cyclic l
  fixed : Fixed l
  killed : Kills l

lemma small (nd : l.Nodup) (lo : 1 ≤ l.length) (hi : l.length ≤ 3) : Stable l := by
  have k : Q l ≤ rel l := (small_Q nd lo hi).le
  constructor
  · exact fun _ _ _ => k.trans le_sup_left
  · exact k.trans le_sup_right
  · exact fun _ _ p _ m => plus_rel _ (p.rel_diff (k m))
  · intro z hz v m
    obtain ⟨a,b⟩ := frame_outer (k m) z
    refine ⟨plus_rel _ a,plus_rel _ b,?_⟩
    intro i hi
    have h : Insertion i z l := ⟨nd,hi,hz⟩
    exact plus_rel _ (h.split_rel (k m))

end
end Br4.LV

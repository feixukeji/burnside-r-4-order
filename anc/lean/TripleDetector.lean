import NormalRead

/-! The triple representative and all its separated extensions have extra-mark value one. The number of unpaired actors is positive and even. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {r i : ℕ} [DecidableEq I] {x y z : I} {w t s : List I}
set_option maxHeartbeats 1100000

open LV
variable {p : Blocks I} {a : I}

theorem triple_detect (b : I→Bool)
    (sq : ∀ x y, (x,y)∈pairs p → b x=true)
    (d : (a::wide p t).Nodup) (k : z∈t) (e : t.length%2=0) (ne : p≠[]) :
    ∃ v∈words (narrow p t), sumAll p v∈Q (wide p t) ∧ endFunctional b (pairs p) a z v=1 := by
  have l := List.length_pos_of_mem k
  induction p with
  | nil => contradiction
  | cons i p ih =>
    rcases i with ⟨x,y,r⟩
    have n := d.tail
    have nd := d.sublist ((wide_sub ((x,y,r)::p) t).cons₂ a)
    by_cases c : p=[]
    · subst p
      have m : Third x y r (x::r::t) := wide_third n
      obtain ⟨u,g,b₁,b₂⟩ := m.special (by simp;omega) (by simp;omega)
      refine ⟨u,g,?_,?_⟩
      · rw [sumAll,LinearMap.comp_apply,sumAll,LinearMap.id_apply,complete,
          LinearMap.comp_apply,←Q_perm (wide_perm [] x y r t)]
        exact b₂
      have h := (show TwoNew x r t from ⟨m.ins.nd⟩).apart z k
      exact (normal_last b m.both (by simp [k]) h.1 h.2 (List.nodup_cons.mp nd).1 g).trans b₁
    have n' : (a::wide p t).Nodup :=
      d.sublist (((((List.Sublist.refl _).cons r).cons y).cons x).cons₂ a)
    obtain ⟨u,g,d₁,b₁⟩ := ih (fun x y m => sq x y (List.mem_cons_of_mem _ m)) n' c
    have nz : wide p t≠[] := List.length_pos_iff.mp (by rw [wide_len];omega)
    have nt : narrow p t≠[] := List.length_pos_iff.mp (by rw [narrow_len];omega)
    exact ⟨_,front_mem x r nt g,add_triple n nz g d₁,
      (normal_peel b (sq x r List.mem_cons_self) nd k g).trans b₁⟩

end
end Br4.NextMark

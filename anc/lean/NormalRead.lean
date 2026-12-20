import CircuitDescent

/-! The extra-mark endpoint functional is linear on list vectors and unchanged by adjoining a fresh triple. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {r i : ℕ} [DecidableEq I] {x y z : I} {w t s : List I}
set_option maxHeartbeats 1100000

open LV

variable {p : List (I × I)} {a : I}
def endFunctional (b : I → Bool) (p : List (I × I)) (a z : I) :=
  applyTo (fun w => normal b p (a::w) (solo z))

lemma normal_last (b : I → Bool) (r : Pair x y w)
    (k : z∈w) (j : z≠x) (n : z≠y) (d : a∉w)
    {v : V I} (m : v∈words w) :
    endFunctional b [(x,y)] a z v=ends x y v := by
  apply eq_on m
  intro l q
  rw [endFunctional,app_wt]
  exact last_read b (r.order q) (q.mem_iff.mpr k) j n (mt q.mem_iff.mp d)

theorem normal_peel (b : I → Bool) (sq : b x=true)
    (d : (a::x::y::pack p t).Nodup) (k : z∈t)
    {v : V I} (m : v∈words (pack p t)) :
    endFunctional b ((x,y)::p) a z (front x y v) = endFunctional b p a z v := by
  refine eq_on (f:=(endFunctional b ((x,y)::p) a z).comp (front x y)) m ?_
  intro w q
  cases w with
  | nil => exact (by simpa using (q.mem_iff.mpr (pack_mem p k) : z∈[]))
  | cons i w =>
    have u : TwoNew x y (a::i::w) := by
      have r : (x::y::a::i::w).Perm (a::x::y::pack p t) :=
        ((List.perm_middle (l₁:=[x,y]) (a:=a) (l₂:=i::w))).trans (((q.cons y).cons x).cons a)
      exact ⟨r.nodup_iff.mpr d⟩
    have g : (pack p (a::t)).Perm (a::i::w) :=
      (pack_before p a t).symm.trans (q.symm.cons a)
    have a₁ : a∉pack p t := fun m => (List.nodup_cons.mp d).1 (by simp [m])
    have n : a∉pack p [] := fun m => a₁ (by rw [pack_right];exact List.mem_append_left _ m)
    rw [LinearMap.comp_apply,front_wt,endFunctional,endFunctional,app_wt,app_wt]
    exact peel_selected u g b sq (fun h => a₁ (h ▸ pack_mem p k)) n

end
end Br4.NextMark

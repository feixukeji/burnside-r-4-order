import ReadFamily

/-! Reading the opposite-end coefficient on individual words. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

variable [DecidableEq I]
omit [Group A] [AddCommGroup C] [Module F C] in
lemma ends_pair (nd : (x::w++[y]).Nodup) : ends x y (wt (x::w++[y]))=1 := by
  rw [ends_wt]
  have h := EndTest.exact_test (s:=[]) (w:=w) (t:=[]) nd
  simpa using congrArg Multiplicative.toAdd h

omit [Group A] [AddCommGroup C] [Module F C] in
lemma ends_early (nd : (x::(s++y::t)).Nodup) (k : t≠[]) :
    ends x y (wt (x::(s++y::t)))=0 := by
  rw [ends_wt]
  have h := EndTest.exact_test (s:=[]) (w:=s) (t:=t) nd
  simpa [k] using congrArg Multiplicative.toAdd h

omit [Group A] [AddCommGroup C] [Module F C] in
lemma ends_late (nd : (s++x::(t++[y])).Nodup) (k : s≠[]) :
    ends x y (wt (s++x::(t++[y])))=0 := by
  rw [ends_wt]
  have h := EndTest.exact_test (s:=s) (w:=t) (t:=[]) nd
  simpa [k] using congrArg Multiplicative.toAdd h

end
end Br4.Fold

import TripleProbe

/-! The six-term contraction preserves all the old readings. -/
namespace Br4.Plane
open Tone Finset Subgroup
noncomputable section
variable {I J : Type} [DecidableEq I] [DecidableEq J] {x y z : I} {l w : List I}
  {f : I → J}
set_option maxHeartbeats 950000

omit [DecidableEq J] in
theorem Three.recover_six (h : Three x y z l f) {a : I} (q : (a::w).Perm l) :
    h.recover (∏ u ∈ six x y z, column _ (around (a::w) u)) = column _ (a::w) := by
  funext P
  change (∏ u ∈ six x y z, column (x::y::z::l) (around (a::w) u)) (h.panel P) = _
  rw [Finset.prod_apply]
  simp only [column,←ofAdd_sum]
  apply congrArg Multiplicative.ofAdd
  let R := h.grow P
  let G := fun u c => if u=axis then actAt P.val (a::w) c else 0
  have dep : Depends (rest P.val l) (G axis) := by simpa [G] using act_dep P.val q
  have id := (axisSplit P).recovery G dep (fun _ => if_neg (by decide))
  change (∑ u ∈ six x y z, ∑ r ∈ R.vars.powerset, actAt R (around (a::w) u) (color r)) =
    total P.val.vars (actAt P.val (a::w))
  rw [sum_comm]
  refine Eq.trans ?_ (id.trans ?_)
  · exact sum_congr rfl (fun i _ => h.local_id P q (color i) rfl)
  · simp [total,G]

lemma Three.read (h : Three x y z l f) (a : J) (b : List J) :
    h.recover (bundle (x::y::z::l) f (f x::a::f x::f x::b)) = bundle l f (a::b) := by
  rw [h.expand,map_prod,bundle]
  apply prod_congr rfl
  intro w hw
  obtain ⟨q,e⟩ := lifts_iff.mp hw
  obtain ⟨_,_,rfl,_⟩ := List.map_eq_cons_iff.mp e
  exact h.recover_six q

theorem Three.lower (h : Three x y z l f) (ne : l ≠ []) :
    Nat.card (bundles l f) ≤ Nat.card (bundles (x::y::z::l) f) := by
  apply compare (f:=h.recover)
  apply bundles_le
  intro v hv
  cases v with
  | nil => exact (ne (List.map_eq_nil_iff.mp (List.perm_nil.mp hv.symm))).elim
  | cons a b =>
    have s : (f x::a::f x::f x::b).Perm ((x::y::z::l).map f) := by
      simp only [List.map_cons,h.second,h.third]
      exact (around_perm _ _ _ _ _).trans (((hv.cons _).cons _).cons _)
    exact ⟨_,in_bundle s,h.read a b⟩

end
end Br4.Plane

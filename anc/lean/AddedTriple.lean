import TripleChain

/-! Separated insertion of any further triple preserves the vanishing of all polarized path readings on the expanded list. -/
namespace Br4.LV
open Submodule Triples
noncomputable section
variable {I : Type} [DecidableEq I] {l w s t : List I} {x y z : I} {v : V I}
set_option maxHeartbeats 1100000

variable {p : Blocks I} {a b c : I}

theorem chain_front (h : TwoNew x y (wide p l)) (m : v∈words (narrow p l)) :
    sumAll p (front x y v) + front x y (sumAll p v) ∈ floorJ x y (x::y::wide p l) := by
  induction p generalizing l with
  | nil =>
    rw [sumAll,LinearMap.id_apply,LinearMap.id_apply,LV.two]
    exact zero_mem _
  | cons i p ih =>
    rcases i with ⟨a,b,c⟩
    have t := wide_third h.nd
    have o := wide_perm p a b c l
    have h₀ := h.order o
    have r := h₀.remote_pair t.ins.pair
    have s := h₀.drop.remote_pair t.both
    have r₁ := ((wide_two a c p l).cons y).cons x
    have f₁ := ih (h₀.drop.order (wide_two a c p l)) ((words_perm (narrow_two a c p l)).ge m)
    rw [floorJ_perm _ _ r₁] at f₁
    have k := (h₀.longer t).far_J h₀.drop.pair r s f₁
    have perm : (b::x::y::a::c::wide p l).Perm (x::y::b::a::c::wide p l) :=
      (List.perm_middle (l₁:=[x,y])).symm
    rw [map_add,floorJ_perm _ _ perm] at k
    have g := h₀.through t (chain_pair h.nd m)
    have j := Submodule.add_mem _ k g
    rw [bridge,floorJ_perm _ _ ((o.cons y).cons x)] at j
    rw [sumAll,LinearMap.comp_apply,LinearMap.comp_apply]
    exact j

lemma all_in_Q (h : (wide ((a,b,c)::p) l).Nodup) (m : sumAll p v ∈ floorJ a c (a::c::wide p l)) :
    sumAll ((a,b,c)::p) v ∈ Q (wide ((a,b,c)::p) l) := by
  rw [sumAll,LinearMap.comp_apply,←Q_perm (wide_perm p a b c l)]
  exact (wide_third h).complete_kill m

theorem add_triple (h : (wide ((a,b,c)::p) l).Nodup) (ne : wide p l ≠ [])
    (m : v∈words (narrow p l)) (d : sumAll p v ∈ Q (wide p l)) :
    sumAll ((a,b,c)::p) (front a c v) ∈ Q (wide ((a,b,c)::p) l) := by
  have t : TwoNew a c (wide p l) := ⟨(wide_third h).ins.nd⟩
  apply all_in_Q h
  have a₁ := chain_front t m
  rw [←separated_kernel t ne] at d
  have k : front a c (sumAll p v) ∈ floorJ a c (a::c::wide p l) := d.2
  exact (Submodule.add_mem_iff_left _ k).mp a₁

end
end Br4.LV

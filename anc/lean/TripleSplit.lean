import FoldPoint

/-! The full six-term lift of a merged triple kills J on paths, including the adjacent relation. -/
namespace Br4.LV
open Submodule Triples
noncomputable section
variable {I : Type} [DecidableEq I] {l w s t : List I} {x y z : I} {v : V I}
set_option maxHeartbeats 1100000

def lifted (x y z : I) := (fan x y z).comp (j x y)
def complete (x y z : I) := (sym x y z).comp (j x y)

lemma Third.lift_words (h : Third x y z l) (m : v ∈ words l) :
    lifted x y z v ∈ words (y::l) := by
  rw [lifted,LinearMap.comp_apply]
  exact fan_mem h.tri (h.ins.j_mem m)
lemma Third.all_words (h : Third x y z l) (m : v ∈ words l) :
    complete x y z v ∈ words (y::l) := by
  rw [complete,LinearMap.comp_apply,sym,LinearMap.comp_apply]
  exact h.ins.pair.diff_mem (fan_mem h.tri (h.ins.j_mem m))

lemma Third.split_all (h : Third x y z l) (v : V I) :
    complete x y z v = fan x y z (phi x y v) := by
  rw [complete,LinearMap.comp_apply,sym_def h.tri,phi,LinearMap.comp_apply]

lemma Third.adj_zero (h : Third x y z l) (q : (s++x::z::t).Perm l) :
    complete x y z (wt (s++x::z::t)) ∈ rel (y::l) := by
  have d := (h.ins.target q)
  rw [h.ins.expand_at q] at d
  have r : (s++x::z::y::t).Perm (y::l) :=
    ((List.Perm.cons x (.swap _ _ _)).append_left s).trans d
  have a := TriplesSide h.tri
  have e₁ : (s++x::y::z::t).map (Equiv.swap y z)=s++x::z::y::t := by
    simpa using tau_layout h.tri.last (s:=s++[x]) (t:=[]) (r:=t) (by simpa using d)
  have e₂ : (s++x::y::z::t).map (Equiv.swap x z)=s++z::y::x::t :=
    tau_layout a (s:=s) (t:=[y]) (r:=t) d
  have e₃ : (s++z::x::y::t).map (Equiv.swap x y)=s++z::y::x::t := by
    have p := ((List.Perm.swap x z _).append_left s).trans r
    simpa using tau_layout h.tri.first (s:=s++[z]) (t:=[]) (r:=t) (by simpa using p)
  have g : TwoNew x y (s++z::t) :=
    ⟨((sep_order x y (List.Perm.refl (s++z::t))).symm.trans r).nodup_iff.mpr h.tri.first.nd⟩
  have m := g.modified_zero (show z∈s++z::t by simp) (word _)
  have o := (sep_order x y (List.Perm.refl (s++z::t))).symm.trans r
  obtain ⟨b,c⟩ := lone g.nd
  rw [rel_perm o,mod_at _ _ b c,add_comm (wt (s++x::z::y::t))] at m
  rw [complete,LinearMap.comp_apply,sym,LinearMap.comp_apply,fan_eq,j_wt,h.ins.expand_at q,
    tau_wt,tau_wt,e₁,e₂,←e₃,←tau_wt,map_add,show ∀ p : V I, diff x y (tau x y p)=diff x y p from
      fun p => by rw [diff_eq,tau_sq,add_comm,diff_eq],←map_add]
  exact m

theorem Third.complete_kill (h : Third x y z l) :
    floorJ x z l ≤ (Q (y::l)).comap (complete x y z) := by
  refine sup_le ?_ (sup_le ?_ (adj_le fun _ _ q =>
    rel_Q h.tri.first.nd (h.adj_zero q)))
  · intro v m
    rw [mem_comap,h.split_all]
    exact fan_Q h.tri (h.ins.split_Q (rel_Q h.ins.nd m))
  rintro _ ⟨v,m,rfl⟩
  rw [mem_comap,complete,LinearMap.comp_apply]
  exact h.sym_Q m

end
end Br4.LV

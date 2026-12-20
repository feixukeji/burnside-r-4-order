import TripleEnds
import FoldEnds

/-! The odd triple representative exists already with four actors. Its full symmetrization vanishes on every path reading. -/
namespace Br4.LV
open Submodule Triples
noncomputable section
variable {I : Type} [DecidableEq I] {l w s t : List I} {x y z : I} {v : V I}
set_option maxHeartbeats 1100000

lemma Third.adjust (h : Third x y z l) :
    ∃ u ∈ words (y::l), ends x y u=1 ∧ triEnd x y z u=0 ∧ sym x y z u=0 := by
  obtain ⟨r,q,_⟩ := h.both.expose
  have a := ((List.Perm.swap _ _ _).trans (q.cons y))
  have g := h.ins.pair.end_order a
  let w := x::(z::r++[y])
  have b : wt w ∈ words (y::l) := atom g
  have m : ends x y (wt w)=1 := Fold.ends_pair (w:=z::r) (g.nodup_iff.mpr h.ins.pair.nd)
  have n : ends x z (wt w)=0 := Fold.ends_early (s:=[]) (t:=r++[y])
    (g.nodup_iff.mpr h.ins.pair.nd) (by simp)
  exact ⟨_,h.tri.last.diff_mem b,by rw [diff_eq,map_add,m,end_tau,
    Equiv.swap_apply_of_ne_of_ne h.ins.ne h.both.ne,Equiv.swap_apply_left,n,add_zero],
    triEnd_last h.tri _,sym_last h.tri _⟩

theorem Third.special (h : Third x y z l) (big : 4≤l.length) (even : l.length%2=0) :
    ∃ v ∈ words l, ends x z v=1 ∧ sym x y z (j x y v) ∈ Q (y::l) := by
  obtain ⟨a,m,e,g⟩ := h.ins.pair.even_end (by simp;omega) (by simp;omega)
  obtain ⟨u,n,r,s,t⟩ := h.adjust
  have q := h.ins.pair.delta_zero (by simp;omega) (add_mem m n)
    (by rw [map_add,e,r,LV.two])
  rw [←h.ins.phi_range] at q
  obtain ⟨d,b,_,⟨v,w,rfl⟩,k⟩ := mem_sup.mp q
  refine ⟨v,w,?_,?_⟩
  · have side := TriplesSide h.tri
    have z₁ : triEnd x y z (a+u)=1 := by
      rw [map_add,s,add_zero,three_ends h.tri,e,side.end_zero g,add_zero]
    rw [three_ends h.tri,map_add,e,r,LV.two,zero_add,←k,map_add,side.end_zero (plus_Q h.tri.first.nd b),
      zero_add] at z₁
    rw [←h.end_merge w,three_ends h.tri,h.end_join w,zero_add]
    exact z₁
  have d₁ := fan_Q h.tri (plus_Q h.tri.first.nd b)
  have d₂ := fan_Q h.tri g
  have b₁ : fan x y z (d+phi x y v) ∈ Q (y::l) := by
    rw [k,←sym_def h.tri,map_add,t,add_zero,sym_def h.tri];exact d₂
  rw [map_add] at b₁
  rw [sym_def h.tri,show diff x y (j x y v)=phi x y v from rfl]
  exact (Submodule.add_mem_iff_right _ d₁).mp b₁

end
end Br4.LV

import ThirdColor

/-! Interchanging the ordinary and square positions has zero full symmetrization on paths. The end coefficient after averaging is the sum of three ends. -/
namespace Br4.LV
open Submodule Triples
noncomputable section
variable {I : Type} [DecidableEq I] {l w s t : List I} {x y z : I} {v : V I}
set_option maxHeartbeats 1100000

open Plane
open Plane.Tone (zero)

lemma Third.sym_eq (h : Third x y z l) (m : v ∈ words l) (r o : Tone) (g : I → Tone) :
    see r o g (sym x y z (j x y v)) = see r o g (sym x y z (j x y (tau x z v))) := by
  let t := fun a b => see r o (insertColors x z g a b) v
  have a (i : Tone) : t zero i=0 := see_dead m _ _ _ h.both.left (by simp [insertColors])
  have b (i : Tone) : t i zero=0 := see_dead m _ _ _ h.both.right
    (by simp [insertColors,h.both.ne.symm])
  rw [h.sym_color m,h.sym_color (h.both.tau_mem m)]
  simp only [see_tau,flip_insert _ _ h.both.ne]
  exact tone_sum t _ _ _ a b

theorem Third.sym_Q (h : Third x y z l) (m : v ∈ words l) :
    sym x y z (j x y (diff x z v)) ∈ Q (y::l) := by
  refine mem_Q.mpr ⟨h.ins.pair.diff_mem (fan_mem h.tri (h.ins.j_mem (h.both.diff_mem m))),?_⟩
  intro P _
  rw [listen_total]
  apply Finset.sum_eq_zero
  intro c _
  rw [paint,diff_eq,map_add,map_add,map_add,h.sym_eq m,LV.two]

lemma end_swap (x y : I) : ends x y=ends y x := by
  apply lin_ext
  intro w
  have e : EndTest.mark x y=EndTest.mark y x := by
    funext i;simp only [EndTest.mark,or_comm]
  rw [ends_wt,ends_wt,EndTest.test,e,EndTest.test]

lemma end_tau (a b x y : I) (v : V I) :
    ends a b (tau x y v) = ends (Equiv.swap x y a) (Equiv.swap x y b) v := by
  have e : EndTest.mark a b ∘ Equiv.swap x y =
      EndTest.mark (Equiv.swap x y a) (Equiv.swap x y b) := by
    funext i
    have k (j) : Equiv.swap x y i = j ↔ i=Equiv.swap x y j :=
      (Equiv.swap x y).apply_eq_iff_eq_symm_apply
    simp only [Function.comp_apply,EndTest.mark,k]
  induction v using all_ind with
  | z => simp
  | a _ _ h k => rw [map_add,map_add,map_add,h,k]
  | m _ => rw [tau_wt,ends_wt,ends_wt,EndTest.test,List.map_map,e,EndTest.test]

lemma end_fan (h : Triangle x y z l) (v : V I) :
    ends x y (fan x y z v) = triEnd x y z v := by
  rw [fan_eq,map_add,map_add,end_tau,end_tau,Equiv.swap_apply_of_ne_of_ne h.first.ne h.side,
    Equiv.swap_apply_of_ne_of_ne h.first.ne.symm h.last.ne,Equiv.swap_apply_left,
    Equiv.swap_apply_left,end_swap z y,triEnd_eq]

end
end Br4.LV

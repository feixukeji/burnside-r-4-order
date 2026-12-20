import TripleAverage

/-! The six orders of three occurrences give a symmetric tensor in the two slots before splitting. -/
namespace Br4.LV
open Submodule Triples
noncomputable section
variable {I : Type} [DecidableEq I] {l w s t : List I} {x y z : I} {v : V I}
set_option maxHeartbeats 1100000

open Plane
open Plane.Tone (zero axis p t)

lemma see_tau (x z : I) (r o : Tone) (g : I → Tone) (v : V I) :
    see r o g (tau x z v) = see r o (g ∘ Equiv.swap x z) v := by
  induction v using all_ind with
  | z => simp
  | a _ _ h k => rw [map_add,map_add,map_add,h,k]
  | m _ => rw [tau_wt,see_wt,List.map_map,see_wt]

lemma flip_insert (x z : I) (d : x≠z) (g : I → Tone) (a b : Tone) :
    insertColors x z g a b ∘ Equiv.swap x z = insertColors x z g b a := by
  funext i
  by_cases hx : i=x
  · subst i;simp [insertColors,d.symm]
  by_cases hz : i=z
  · subst i;simp [insertColors,d.symm]
  rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hx hz]
  simp [insertColors,hx,hz]

lemma Third.sym_color (h : Third x y z l) (m : v ∈ words l) (r o : Tone) (g : I → Tone) :
    let t := fun a b => see r o (insertColors x z g a b) v
    see r o g (sym x y z (j x y v)) =
      t (bracket (g x) (g y)) (g z) + t (bracket (g x) (g z)) (g y) +
      t (bracket (g z) (g y)) (g x) := by
  dsimp only
  rw [sym_def h.tri,show diff x y (j x y v)=phi x y v from rfl,fan_eq,map_add,map_add,see_tau,see_tau,
    h.ins.see_split m,h.ins.see_split m,h.ins.see_split m]
  refine congrArg₂ _ (congrArg₂ _ (see_eq m r o ?_) (see_eq m r o ?_)) (see_eq m r o ?_)
  · intro i _
    by_cases k : i=z
    · subst i; simp [insertColors]
    simp [insertColors,k]
  · intro i hi
    have ne : i≠y := fun k => h.ins.fresh (k ▸ hi)
    simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h.ins.ne h.both.ne,
      Equiv.swap_apply_left]
    by_cases k : i=z
    · subst i; simp [insertColors]
    simp [insertColors,k,Equiv.swap_apply_of_ne_of_ne ne k]
  · intro i _
    simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h.ins.ne.symm h.zne.symm,
      Equiv.swap_apply_left]
    by_cases k : i=z
    · subst i; simp [insertColors]
    by_cases a : i=x
    · subst i; simp [insertColors]
    simp [insertColors,k,Equiv.swap_apply_of_ne_of_ne a k]

lemma tone_sum (R : Tone → Tone → F) (a b c : Tone)
    (l : ∀ i, R zero i=0) (h : ∀ i, R i zero=0) :
    R (bracket a b) c + R (bracket a c) b + R (bracket c b) a =
    R c (bracket a b) + R b (bracket a c) + R a (bracket c b) := by
  cases a <;> cases b <;> cases c <;>
    simp only [bracket,l,h,zero_add,add_zero,LV.two] <;> ac_rfl

end
end Br4.LV

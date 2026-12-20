import AddedTriple

/-! The color evaluation of a fully polarized triple is the alternating three-form times a contraction. Two interlaced contractions vanish with no other actors. -/
namespace Br4.LV
open Submodule Triples
noncomputable section
variable {I : Type} [DecidableEq I] {l w s t : List I} {x y z : I} {v : V I}
set_option maxHeartbeats 1100000

open Plane Plane.Tone

def sweep (R : Tone → Tone → F) := R axis axis + R Tone.p Tone.t + R Tone.t Tone.p

theorem sweep_eq (R : Tone → Tone → F) (a b c : Tone)
    (l : ∀ i, R zero i=0) (h : ∀ i, R i zero=0) :
    R (bracket a b) c + R (bracket a c) b + R (bracket c b) a =
    dot (bracket a b) c * sweep R := by
  cases a <;> cases b <;> cases c <;>
    simp [bracket,dot,sweep,l,h,LV.two]
    <;> ac_rfl

theorem Third.sweep_color (h : Third x y z l) (m : v ∈ words l) (r o : Tone) (g : I → Tone) :
    see r o g (complete x y z v) = dot (bracket (g x) (g y)) (g z) *
      sweep (fun a b => see r o (insertColors x z g a b) v) := by
  rw [complete,LinearMap.comp_apply,h.sym_color m]
  refine sweep_eq (fun a b => see r o (insertColors x z g a b) v) (g x) (g y) (g z) ?_ ?_
  · intro i;exact see_dead m r o _ h.both.left (by simp [insertColors])
  intro i;exact see_dead m r o _ h.both.right (by simp [insertColors,h.both.ne.symm])

lemma sweep_scale (R : Tone → Tone → F) (a : F) :
    sweep (fun i j => a*R i j) = a*sweep R := by unfold sweep;ring

lemma crossed_zero (r o : Tone) :
    sweep (fun a c => sweep (fun b d => comb r o [a,b,c,d])) = 0 := by
  cases r <;> cases o <;> decide +kernel

end
end Br4.LV

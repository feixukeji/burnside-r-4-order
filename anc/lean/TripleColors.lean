import PlaneLaws

/-! Terminal three-actor relation and contraction, in the line-plane basis. -/
namespace Br4.Plane
open Tone
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000

def triple (a b x y z : Tone) :=
  comb a b [x,z,y] + comb a b [x,y,z] + comb a b [z,x,y]

lemma triple_sym (a b x y z : Tone) : triple a b x y z = triple a b y x z := by
  let l := [zero,axis,p,t]
  have mem (u : Tone) : u ∈ l := by cases u <;> decide
  have test : ∀ a ∈ l, ∀ b ∈ l, ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l,
      triple a b x y z = triple a b y x z := by decide +kernel
  exact test a (mem _) b (mem _) x (mem _) y (mem _) z (mem _)

lemma triple_trace (a b z : Tone) :
    triple a b axis axis z + (triple a b p t z + triple a b t p z) = comb a b [z] := by
  cases a <;> cases b <;> cases z <;> decide

end Br4.Plane

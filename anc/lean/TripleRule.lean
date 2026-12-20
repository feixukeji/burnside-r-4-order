import TripleColors

/-! Local identity for a triple around one other actor. If the third
new slot is on the line, only an oppositely colored pair survives. -/
namespace Br4.Plane
open Tone
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000

def sixColors (f : W → F) (u v a : Tone) :=
  f [u,a,v,axis] + (f [u,a,axis,v] + (f [v,a,u,axis] + (f [v,a,axis,u] +
    (f [axis,a,u,v] + f [axis,a,v,u]))))

lemma six_base (i j u v a : Tone) :
    sixColors (comb i j) u v a =
      if bracket u v = axis then comb i j [a] else 0 := by
  let l := [zero,axis,p,t]
  have mem (z : Tone) : z ∈ l := by cases z <;> decide
  have test : ∀ i ∈ l, ∀ j ∈ l, ∀ u ∈ l, ∀ v ∈ l, ∀ a ∈ l,
      sixColors (comb i j) u v a =
      if bracket u v = axis then comb i j [a] else 0 := by decide +kernel
  exact test i (mem _) j (mem _) u (mem _) v (mem _) a (mem _)

theorem six_tail (i j u v a : Tone) (w : W) :
    sixColors (fun l => comb i j (l++w)) u v a =
      if bracket u v = axis then comb i j (a::w) else 0 := by
  induction w using List.reverseRecOn generalizing j with
  | nil => simpa using six_base i j u v a
  | append_singleton w b ih =>
    simp only [←List.append_assoc,←List.cons_append,comb_append]
    exact ih _

end Br4.Plane

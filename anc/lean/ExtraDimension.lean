import LastTriple
import OnlyDouble

/-! The last repeated label yields an extra coordinate in even arity.
Peeling earlier labels preserves the number of nontripled actors. -/
namespace Br4.Plane
variable {I J : Type} [DecidableEq I] [DecidableEq J]
set_option maxHeartbeats 1400000

theorem bundles_extra (l : List I) (f : I → J) (nd : l.Nodup)
    (bd : bounded (l.map f)) (big : 4 ≤ (light (l.map f)).card+1)
    (even : ((light (l.map f)).card+1)%2=0) (rep : ¬(l.map f).Nodup) :
    2^(b ((light (l.map f)).card+1)+1) ≤ Nat.card (bundles l f) := by
  induction l using WellFounded.induction (InvImage.wf List.length Nat.lt_wfRel.wf) with
  | h l ih =>
    rcases peel nd bd rep with ⟨x,y,t,q,h⟩|⟨x,y,z,t,q,h⟩
    · have g := q.map f
      rw [List.map_cons,List.map_cons,h.same] at g
      have eq : light (l.map f) = light ((x::t).map f) :=
        (light_perm g.symm).trans (shorten_two h.absent)
      rw [eq] at big even ⊢
      have un : (x::t).Nodup := List.nodup_cons.mpr ⟨h.left,h.toFresh.nd⟩
      have lt : (x::t).length < l.length := by rw [←q.length_eq];simp
      refine le_trans ?_ (reorder_lower q f)
      by_cases m : ((x::t).map f).Nodup
      · rw [light_nodup m,List.length_map,List.length_cons] at big even ⊢
        rw [List.map_cons] at m
        exact h.bonus (List.nodup_cons.mp m).2 (by omega) (by omega)
      exact (ih _ lt un (bounded_tail (bounded_perm bd g)) big even m).trans h.lower
    · have g := q.map f
      simp only [List.map_cons,h.second,h.third] at g
      have eq : light (l.map f) = light (t.map f) :=
        (light_perm g.symm).trans (shorten_three h.absent)
      rw [eq] at big even ⊢
      have un := (List.nodup_cons.mp h.fresh.nd).2
      have lt : t.length < l.length := by rw [←q.length_eq];simp;omega
      refine le_trans ?_ (reorder_lower q f)
      by_cases m : (t.map f).Nodup
      · rw [light_nodup m,List.length_map] at big even ⊢
        exact h.bonus m (by omega) even
      have ne : t ≠ [] := by intro e;simp [e] at m
      exact (ih _ lt un (bounded_tail (bounded_tail (bounded_tail (bounded_perm bd g))))
        big even m).trans (h.lower ne)

end Br4.Plane

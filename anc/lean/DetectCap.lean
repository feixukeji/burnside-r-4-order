import Resolved

/-! The sum of the contracted end readings is (m+1)E. For even
m it separates the contracted column from the ordinary span. -/
namespace Br4.Plane
open Tone Port Finset
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l : List I}
set_option maxHeartbeats 1100000

lemma Fresh.cap_eq (h : Fresh x y l) (f : Port I → Tone) (u v : Tone) :
    cap (f basePoint) (f tip) (l.map (f ∘ actor)) u v =
    event (x::l++[y]) (put (actor x) (actor y) u v f) := by
  let e := put (actor x) (actor y) u v f
  have g : l.map (e ∘ actor) = l.map (f ∘ actor) := by
    apply List.map_congr_left
    intro i hi
    have z := h.apart _ (List.Subset.refl _) i hi
    simp [e,put,z.1,z.2]
  have a : e (actor x)=u := by simp [e,put]
  have b : e (actor y)=v := by simp [e,put,h.diff.symm]
  change _ = event _ e
  rw [event,List.map_append,List.map_cons,List.map_singleton,g,Function.comp_apply,
    Function.comp_apply,a,b,comb_append]
  rfl

lemma Fresh.resolved_pair (h : Fresh x y l) (d e : Port I) (ne : d≠e) :
    let c := extra d e p t
    resolve (c basePoint) (c tip) (l.map (c ∘ actor)) =
    linePart l d e + sym (term x y (x::l++[y])) d e := by
  have z : extra d e p t = extra e d t p := by
    funext i;simp only [extra,put];split_ifs <;> first | rfl | grind
  dsimp only
  rw [resolve,h.cap_eq _ p t,h.cap_eq _ t p]
  unfold linePart
  dsimp only
  rw [z,exchange4 _ _ _ _ ne.symm,event_switch,sym,add_comm (term _ _ _ d e)]
  rfl

theorem Fresh.closed_sum (h : Fresh x y l) :
    allEnds h.nd (closedColumn l) = Multiplicative.ofAdd (1+((l.length+1 : ℕ) : F)) := by
  apply Multiplicative.toAdd.injective
  let f := fun d e => (atPair h.nd d e (closedColumn l)).toAdd
  change wedge (ports l) f = 1+((l.length+1 : ℕ) : F)
  have z : wedge (ports l) f = wedge (ports l)
      (fun d e => linePart l d e + sym (term x y (x::l++[y])) d e) := by
    apply wedge_eq (ports_nd h.nd)
    intro d hd e he ne
    unfold f
    rw [atPair,dif_pos (And.intro hd (And.intro he ne))]
    let g := selected_ok h.nd hd he ne
    change total ∅ (closeAt (usePorts g).val l) = _
    rw [total,powerset_empty,sum_singleton]
    change resolve ((color ∅ ∘ fixed d e) basePoint) ((color ∅ ∘ fixed d e) tip)
      (l.map ((color ∅ ∘ fixed d e) ∘ actor)) = _
    rw [color_fixed]
    exact h.resolved_pair d e ne
  rw [z,wedge_add,line_sum]
  exact congrArg (1+·) (h.at_ends (.refl _))

theorem Fresh.outside_span (h : Fresh x y l) (big : 2 ≤ l.length) (even : (l.length+1)%2=0) :
    closedColumn l ∉ span l := by
  intro m
  have z := MonoidHom.mem_ker.mp (allEnds_zero h.nd big m)
  have k : ((l.length+1 : ℕ) : F) = 0 := by
    have a : l.length+1=2*((l.length+1)/2) := by omega
    rw [a,Nat.cast_mul,show ((2:ℕ) : F)=0 by decide,zero_mul]
  rw [h.closed_sum,k,add_zero] at z
  exact absurd z (by decide)

end
end Br4.Plane

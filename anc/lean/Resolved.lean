import AllEnds
import TripleProbe

/-! Resolve the inverse form between the two ends of a list. In
the six-term sum the last two actors become one bracket. -/
namespace Br4.Plane
open Tone Port Finset
variable {I : Type} [DecidableEq I] {x y : I} {l : List I}
set_option maxHeartbeats 1150000

def cap (i j : Tone) (w : W) (u v : Tone) :=
  comb (bracket i u) (bracket j v) w
def resolve (i j : Tone) (w : W) :=
  cap i j w axis axis + (cap i j w p t + cap i j w t p)

lemma cap_pair (i j : Tone) (w : W) (u v z : Tone) :
    comb i j (u::w++[v,z]) + comb i j (u::w++[z,v]) = cap i j w u (bracket v z) := by
  have a := (local_comb i j (u::w) []).flip v z []
  rw [List.append_nil,List.append_nil,List.append_nil,comb_append] at a
  exact a

lemma cap_zero (i j : Tone) (w : W) (a : Tone) : cap i j w a zero=0 := by
  have h (b : Tone) : dot b zero = 0 := by cases b <;> rfl
  rw [cap,comb,comm j,bracket,h]

lemma cap_dead (i j : Tone) (w : W) (a : Tone) : cap i j w zero a=0 := by
  rw [cap,comm i,bracket];exact comb_zero zero _ _

lemma cap_three (i j : Tone) (w : W) (u v : Tone) :
    cap i j w u (bracket v axis) + (cap i j w v (bracket u axis) +
       cap i j w axis (bracket u v)) =
    if bracket u v=axis then resolve i j w else 0 := by
  cases u <;> cases v <;> simp [bracket,cap_zero,cap_dead,CharTwo.add_self_eq_zero,resolve] <;> ac_rfl

lemma resolve_six (i j : Tone) (w : W) (u v : Tone) :
    comb i j (u::w++[v,axis]) + (comb i j (u::w++[axis,v]) +
    (comb i j (v::w++[u,axis]) + (comb i j (v::w++[axis,u]) +
    (comb i j (axis::w++[u,v]) + comb i j (axis::w++[v,u]))))) =
    if bracket u v=axis then resolve i j w else 0 := by
  rw [←add_assoc,cap_pair,←add_assoc (comb i j (v::w++[u,axis])),cap_pair,cap_pair,cap_three]

def closeAt (P : Probe I) (l : List I) (c : Paint) :=
  resolve (c P.input) (c P.output) (l.map (c ∘ P.label))

omit [DecidableEq I] in
lemma close_dep (P : Probe I) (l : List I) : Depends (rest P l) (closeAt P l) := by
  intro c d eq
  unfold closeAt
  rw [eq _ (by simp [rest] : P.input ∈ _),eq _ (by simp [rest] : P.output ∈ _)]
  exact congrArg _ (List.map_congr_left (fun i hi => eq (P.label i)
    (by simp [rest,List.mem_map_of_mem hi])))

def closedColumn (l : List I) : Vector l :=
  fun P => Multiplicative.ofAdd (total P.val.vars (closeAt P.val l))

def linePart (l : List I) (d e : Port I) : F :=
  let c := extra d e p t
  cap (c basePoint) (c tip) (l.map (c ∘ actor)) axis axis

lemma line_zero_left (i : Tone) (w : W) : cap axis i w axis axis = 0 :=
  comb_zero zero _ _
lemma line_zero_right (i : Tone) (w : W) : cap i axis w axis axis = 0 := by
  have g (u : Tone) : dot u zero = 0 := by cases u <;> rfl
  exact g _

lemma line_sum (l : List I) : wedge (ports l) (linePart l) = 1 := by
  have first : linePart l basePoint tip = 1 := by
    have a : l.map (extra basePoint tip p t ∘ actor) = List.replicate l.length axis := by
      rw [←List.map_map,unmarked (by simp) (by simp),List.length_map]
    simp only [linePart,a]
    change dot ((List.replicate l.length axis).foldl bracket p) t = 1
    rw [line_step];rfl
  have z (j : Port I) (m : j ∈ l.map actor) (d : Port I) : linePart l d j = 0 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    unfold linePart
    by_cases h : d=basePoint
    · subst d
      simp [extra,put,line_zero_right]
    · have r : extra d (actor i) p t basePoint = axis := by simp [extra,put,Ne.symm h]
      simp only [r,line_zero_left]
  have k (d : Port I) : ((l.map actor).map (linePart l d)).sum = 0 := by
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp hv
    exact z _ m _
  have t (w : List (Port I)) (m : w ⊆ l.map actor) : wedge w (linePart l) = 0 := by
    induction w with
    | nil => rfl
    | cons a s ih =>
      rw [wedge,ih (fun _ hv => m (List.mem_cons_of_mem _ hv)),add_zero]
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨j,r,rfl⟩ := List.mem_map.mp hv
      exact z _ (m (List.mem_cons_of_mem _ r)) _
  rw [ports,wedge,wedge,List.map_cons,List.sum_cons,first,k,k,t _ (List.Subset.refl _),
      add_zero,add_zero,add_zero]

end Br4.Plane

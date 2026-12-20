import TripleRule
import TripleFiber

/-! Inserting a separated triple and recovering an arbitrary previous
test. A split of an auxiliary axis slot supplies the two plane ends. -/
namespace Br4.Plane
open Finset Tone Subgroup
noncomputable section
variable {I J : Type} [DecidableEq I] {x y z : I} {l w : List I} {f : I → J}
set_option maxHeartbeats 1400000

def axisSplit (P : Panel l) := Classical.choice (split_axis (l:=rest P.val l) P.property)

omit [DecidableEq I] in
lemma Three.fresh (h : Three x y z l f) : Fresh x y (z::l) :=
  ⟨fun e => (List.nodup_cons.mp h.nd).1 (by simp [e]),
    fun m => (List.nodup_cons.mp h.nd).1 (List.mem_cons_of_mem _ m),
    (List.nodup_cons.mp (List.nodup_cons.mp h.nd).2).1,
    (List.nodup_cons.mp (List.nodup_cons.mp h.nd).2).2⟩

def Three.grow (_h : Three x y z l f) (P : Panel l) : Probe I :=
  let u := axisSplit P
  ⟨u.vars,u.relabel P.val.input,u.relabel P.val.output,
   fun i => if i=x then u.first else if i=y then u.second else if i=z then none
     else u.relabel (P.val.label i)⟩

lemma Three.xval (h : Three x y z l f) (P : Panel l) :
    (h.grow P).label x = (axisSplit P).first := by simp [grow]
lemma Three.yval (h : Three x y z l f) (P : Panel l) :
    (h.grow P).label y = (axisSplit P).second := by simp [grow,h.fresh.diff.symm]
lemma Three.zval (h : Three x y z l f) (P : Panel l) :
    (h.grow P).label z = none := by
  have e := h.fresh.apart _ (List.Subset.refl _) z List.mem_cons_self
  simp [grow,e.1,e.2]

lemma Three.old (h : Three x y z l f) (P : Panel l) (m : w ⊆ l) :
    w.map (h.grow P).label = w.map ((axisSplit P).relabel ∘ P.val.label) := by
  apply List.map_congr_left
  intro i hi
  have e := h.fresh.apart _ (List.Subset.refl _) i (List.mem_cons_of_mem z (m hi))
  have ne : i ≠ z := fun eq => (List.nodup_cons.mp h.fresh.nd).1 (eq ▸ m hi)
  simp [grow,e.1,e.2,ne]

def Three.panel (h : Three x y z l f) (P : Panel l) : Panel (x::y::z::l) :=
  ⟨h.grow P,by
    rw [Probe.valid,List.map_cons,List.map_cons,List.map_cons,h.xval,h.yval,h.zval,h.old _ (List.Subset.refl l)]
    let R := h.grow P
    let u := axisSplit P
    have k := u.valid
    simp only [rest,List.map_cons,List.map_map] at k
    refine (none_ok.mpr k).perm ?_
    exact (List.perm_middle (l₁:=[R.input,R.output,u.first,u.second])).trans
      ((move_two [R.input,R.output] _ _ _).cons none)⟩

def Three.recover (h : Three x y z l f) : Vector (x::y::z::l) →* Vector l where
  toFun v P := v (h.panel P)
  map_one' := rfl
  map_mul' _ _ := rfl

def actAt (P : Probe I) (w : List I) (c : Paint) :=
  comb (c P.input) (c P.output) (w.map (c ∘ P.label))

omit [DecidableEq I] in
lemma act_dep (P : Probe I) (q : w.Perm l) : Depends (rest P l) (actAt P w) := by
  intro c d eq
  unfold actAt
  rw [eq _ (by simp [rest] : P.input ∈ _),eq _ (by simp [rest] : P.output ∈ _)]
  exact congrArg _ (List.map_congr_left (fun i hi => eq (P.label i)
    (by simp [rest,List.mem_map_of_mem (q.mem_iff.mp hi)])))

lemma Three.local_id (h : Three x y z l f) (P : Panel l) {a : I} (q : (a::w).Perm l)
    (c : Paint) (line : c none=axis) :
    (∑ u ∈ six x y z, actAt (h.grow P) (around (a::w) u) c) =
    if bracket (c (axisSplit P).first) (c (axisSplit P).second) = axis then
      actAt P.val (a::w) (c ∘ (axisSplit P).relabel) else 0 := by
  have xy := h.fresh.diff
  have zx := h.fresh.apart _ (List.Subset.refl _) z List.mem_cons_self
  have xz := zx.1.symm
  have yz := zx.2.symm
  have m : a::w ⊆ l := fun _ hi => q.mem_iff.mp hi
  have e := h.old P m
  rw [List.map_cons,List.map_cons] at e
  obtain ⟨ea,ew⟩ := List.cons.inj e
  have s := six_tail (c (h.grow P).input) (c (h.grow P).output)
    (c (axisSplit P).first) (c (axisSplit P).second)
    (c ((axisSplit P).relabel (P.val.label a))) (w.map ((c ∘ (axisSplit P).relabel) ∘ P.val.label))
  simp only [sixColors,List.cons_append,List.nil_append] at s
  have c1 : (x,y,z) ∉ ({(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)} : Finset (Trio I)) := by simp [xy,xz,yz]
  have c2 : (x,z,y) ∉ ({(y,x,z),(y,z,x),(z,x,y),(z,y,x)} : Finset (Trio I)) := by simp [xy,xz]
  have c3 : (y,x,z) ∉ ({(y,z,x),(z,x,y),(z,y,x)} : Finset (Trio I)) := by simp [xz,yz]
  have c4 : (y,z,x) ∉ ({(z,x,y),(z,y,x)} : Finset (Trio I)) := by simp [yz]
  have c5 : (z,x,y) ∉ ({(z,y,x)} : Finset (Trio I)) := by simp [xy]
  rw [six,sum_insert c1,sum_insert c2,sum_insert c3,sum_insert c4,sum_insert c5,sum_singleton]
  simp only [actAt,around,←List.map_map,List.map_cons,Function.comp_apply,h.xval,h.yval,h.zval,ea,ew,line]
  simp only [List.map_map]
  exact s

end
end Br4.Plane

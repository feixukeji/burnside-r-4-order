import SingleRoot

/-! Split the root, which is different from splitting an actor. -/
namespace Br4.Plane
open Finset Tone
noncomputable section
variable {I : Type} [DecidableEq I] {x : I} {l w : List I}
set_option maxHeartbeats 1000000

def rootSplit (P : Panel l) := Classical.choice
  (split_any (l:=P.val.output :: l.map P.val.label) (x:=P.val.input) P.property)

def growRoot (x : I) (P : Panel l) : Probe I :=
  let s := rootSplit P
  ⟨s.vars,s.first,s.relabel P.val.output,
   fun i => if i=x then s.second else s.relabel (P.val.label i)⟩

lemma growRoot_map (m : x ∉ l) (P : Panel l) (q : w.Perm l) :
    (x::w).map (growRoot x P).label =
      (rootSplit P).second :: w.map ((rootSplit P).relabel ∘ P.val.label) := by
  rw [List.map_cons]
  refine congrArg₂ List.cons (by simp [growRoot]) (List.map_congr_left ?_)
  intro i hi
  have ne : i ≠ x := fun eq => m (eq ▸ q.mem_iff.mp hi)
  simp [growRoot,ne]

def larger (m : x ∉ l) (P : Panel l) : Panel (x::l) :=
  ⟨growRoot x P,by
    rw [Probe.valid,growRoot_map m P (.refl _)]
    have e := (rootSplit P).valid
    simp only [List.map_cons,List.map_map] at e
    exact e.perm ((List.Perm.swap _ _ _).cons _)⟩

def recoverRoot (m : x ∉ l) : Vector (x::l) →* Vector l where
  toFun v P := v (larger m P)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem recoverRoot_col (m : x ∉ l) (q : w.Perm l) :
    recoverRoot m (column _ (x::w)) = column _ w := by
  funext P
  let s := rootSplit P
  let G := fun z (c : Paint) => comb z (c P.val.output) (w.map (c ∘ P.val.label))
  have dep : Depends (P.val.output :: l.map P.val.label) (G axis) := by
    intro c d eq
    unfold G
    rw [eq _ List.mem_cons_self]
    exact congrArg _ (List.map_congr_left (fun i hi => eq (P.val.label i)
      (by simp [List.mem_map_of_mem (q.mem_iff.mp hi)])))
  have z (c : Paint) : G zero c = 0 := comb_zero zero _ _
  change Multiplicative.ofAdd (measure (growRoot x P) (x::w)) = _
  apply congrArg Multiplicative.ofAdd
  refine Eq.trans ?_ (s.recovery G dep z)
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [←List.map_map,growRoot_map m P q,List.map_cons]
  simp only [List.map_map]
  rfl

end
end Br4.Plane

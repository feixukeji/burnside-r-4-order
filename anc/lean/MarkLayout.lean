import ActiveReading

/-! The requested profile determines a resolution of the marks. The unpaired singleton chosen for the extra mark gives two ordered atomic slots. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {i s : ℕ} {μ : Mark i → Fin s} {c : Fin s}
variable {p : List (I×I)} {w t : List I} {a b z : I}
set_option maxHeartbeats 1100000

structure Position (s : ℕ) where
  label : Fin s
  sq : Bool
deriving DecidableEq
def Position.slot (u : Position s) := if u.sq then square (x u.label) else letter (x u.label)
def Position.charge (u : Position s) : ℕ := if u.sq then 2 else 1

lemma Position.weight (u : Position s) : u.slot.idx+1=u.charge := by
  rcases u with ⟨a,b⟩;cases b <;> rfl

variable {f : I → Position s}

def names (f : I → Position s) (p : List (I × I)) (t : List I) :=
  (p.map fun d => (f d.1).label)++t.map (fun i => (f i).label)

structure Layout (μ : Mark i → Fin s) (c : Fin s) (f : I → Position s)
    (p : List (I × I)) (t : List I) : Prop where
  covers : (names f p t).Perm (List.finRange s)
  pair : ∀ a b, (a,b)∈p → (f a).label ≠ c ∧ f b=⟨(f a).label,false⟩ ∧
    (Polar.fiber μ (f a).label).length=(f a).charge+1
  rest : ∀ a∈t, if (f a).label=c then (f a).sq=false ∧ (Polar.fiber μ c).length=2
    else (Polar.fiber μ (f a).label).length=(f a).charge

lemma complete_fibers (μ : Mark i → Fin s) {l : List (Fin s)} (q : l.Perm (List.finRange s)) :
    (l.flatMap (Polar.fiber μ)).Perm (List.finRange (i+1)) := by
  have d : (l.flatMap (Polar.fiber μ)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun _ _ => (List.nodup_finRange _).filter _,?_⟩
    refine (q.nodup_iff.mpr (List.nodup_finRange _)).imp ?_
    intro a b ne j m n
    exact ne ((((Polar.fiber_iff μ a j).mp m)).symm.trans ((Polar.fiber_iff μ b j).mp n))
  apply (List.perm_ext_iff_of_nodup d (List.nodup_finRange _)).mpr
  intro j
  exact iff_of_true (List.mem_flatMap.mpr ⟨μ j,q.mem_iff.mpr (List.mem_finRange _),
    (Polar.fiber_iff _ _ _).mpr rfl⟩) (List.mem_finRange _)

def pairMarks : List (Mark i) → PairInput (i+1)
  | [a,b] => .twice a b
  | [a,b,c] => .thrice a b c
  | _ => .twice 0 0

def singleMarks (atC : Prop) [Decidable atC] : List (Mark i) → List (Tile (i+1))
  | [a] => [.atom a]
  | [a,b] => if atC then [.atom a,.atom b] else [.box a b true]
  | _ => []

def stages (μ : Mark i → Fin s) (f : I → Position s) (p : List (I × I)) : Stages I (i+1) :=
  p.map fun d => (d.1,d.2,pairMarks (Polar.fiber μ (f d.1).label))

def fixed (μ : Mark i → Fin s) (c : Fin s) (f : I → Position s) (a : I) :=
  singleMarks ((f a).label=c) (Polar.fiber μ (f a).label)

lemma indices_stages (μ : Mark i → Fin s) (f : I → Position s) (p : List (I × I)) :
    indices (stages μ f p) = p := by
  rw [indices,stages,List.map_map]
  exact (show ∀ l : List (I×I), (l.map fun x => (x.1,x.2))=l from fun l => List.map_id l) p

lemma pair_length {l : List (Mark i)} (h : l.length=2 ∨ l.length=3) :
    (pairMarks l).leaves=l := by
  match l with
  | [_,_] | [_,_,_] => rfl
  | [] | [_] | _::_::_::_::_ => simp at h

lemma single_length {l : List (Mark i)} (k : Prop) [Decidable k] (h : l.length=1 ∨ l.length=2) :
    (singleMarks k l).flatMap Tile.marks=l := by
  match l with
  | [_] => rfl
  | [_,_] => rw [singleMarks];split <;> rfl
  | [] | _::_::_::_ => simp at h

lemma Layout.complete (h : Layout μ c f p t) : Complete (stages μ f p) t (fixed μ c f) := by
  have d := complete_fibers μ h.covers
  rw [names,List.flatMap_append,List.flatMap_map,List.flatMap_map] at d
  have m : inputMarks (stages μ f p)=p.flatMap (fun x => Polar.fiber μ (f x.1).label) := by
    rw [inputMarks,stages,List.flatMap_map]
    apply List.flatMap_congr
    rintro ⟨a,b⟩ m
    have k := (h.pair _ _ m).2.2
    exact pair_length (by dsimp only; unfold Position.charge at k;split at k <;> omega)
  have n : t.flatMap (covered (fixed μ c f))=t.flatMap (fun x => Polar.fiber μ (f x).label) := by
    apply List.flatMap_congr
    intro a e
    have k := h.rest a e
    refine single_length _ ?_
    split at k
    · rename_i g;rw [g,k.2];simp
    unfold Position.charge at k;split at k <;> omega
  rw [Complete,m,n];exact d

end
end Br4.NextMark

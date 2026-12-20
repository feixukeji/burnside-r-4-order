import PlaneTests

/-! Vectors of all plane readings on a list of arbitrary distinct
actor labels. Using an arbitrary alphabet makes it possible to remove
one or two actors without reindexing every coordinate. -/
namespace Br4.Plane
open Burnside Subgroup Finset
noncomputable section

structure Probe (I : Type) where
  vars : Env
  input : Token
  output : Token
  label : I → Token

variable {I : Type} [DecidableEq I] {l w : List I}

def Probe.valid (P : Probe I) (l : List I) := Good P.vars (P.input :: P.output :: l.map P.label)
abbrev Panel (l : List I) := {P : Probe I // P.valid l}
abbrev Vector (l : List I) := Panel l → Bit

def measure (P : Probe I) (w : List I) :=
  total P.vars (fun c => comb (c P.input) (c P.output) (w.map (c ∘ P.label)))
def column (l w : List I) : Vector l :=
  fun p => Multiplicative.ofAdd (measure p.val w)
abbrev Words (l : List I) := ↥(l.permutations.toFinset)
def span (l : List I) := closure (Set.range (fun w : Words l => column l w.val))

lemma word_of (p : w.Perm l) : column l w ∈ span l :=
  Subgroup.subset_closure ⟨⟨w,List.mem_toFinset.mpr (List.mem_permutations.mpr p)⟩,rfl⟩

lemma span_le {S : Subgroup (Vector l)} (h : ∀ w, w.Perm l → column l w ∈ S) :
    span l ≤ S := by
  rw [span,closure_le]
  rintro _ ⟨⟨w,hw⟩,rfl⟩
  exact h _ (List.mem_permutations.mp (List.mem_toFinset.mp hw))

omit [DecidableEq I] in
lemma vector_two (v : Vector l) : v*v=1 := by
  funext i
  exact (show ∀ b : Bit, b*b=1 by decide) (v i)

instance finite_span (l : List I) : Finite (span l) := by
  let f (w : Words l) := column l w.val
  let g := Burnside.combine f (m:=2) (fun i => (pow_two _).trans (vector_two _))
  have sub : span l ≤ g.range := by
    apply span_le
    intro w p
    let u : Words l := ⟨w,List.mem_toFinset.mpr (List.mem_permutations.mpr p)⟩
    exact ⟨unitVector u,combine_unit f _ u⟩
  haveI : Finite g.range := Finite.of_surjective _ g.rangeRestrict_surjective
  exact Finite.of_injective _ (Subgroup.inclusion_injective sub)

omit [DecidableEq I] in
lemma valid_perm {P : Probe I} (h : P.valid l) (p : w.Perm l) : P.valid w :=
  h.perm (((p.map P.label).cons P.output).cons P.input)

def asDiagram {n : ℕ} (P : Panel (Cubic.letters n)) : Diagram n :=
  ⟨P.val.vars,P.val.input,P.val.output,P.val.label,P.property⟩

def readings {n : ℕ} : Cubic.Space n →* Vector (Cubic.letters n) where
  toFun v p := read (asDiagram p) v
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

lemma readings_atom {n : ℕ} {w : Cubic.W n} (h : w.Perm (Cubic.letters n)) :
    readings (PairSpaces.atom w) = column (Cubic.letters n) w :=
  funext fun _ => on_atom _ h

theorem readings_range (n : ℕ) : (readings (n:=n)).range = span (Cubic.letters n) := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    obtain ⟨w,ok,rfl⟩ := PairSpaces.onto_words z
    rw [map_list_prod]
    apply Subgroup.list_prod_mem
    intro y hy
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    rw [readings_atom (ok v hv)]
    exact word_of (ok v hv)
  · exact span_le (fun _ p => ⟨_,readings_atom p⟩)

theorem visible_card (n : ℕ) :
    Nat.card (visible n) = Nat.card (span (Cubic.letters n)) := by
  have h : (panel n).ker = (readings (n:=n)).ker := by
    ext v
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
    constructor
    · intro eq;exact funext fun p => congrFun eq (asDiagram p)
    · intro eq
      funext p
      exact congrFun eq (⟨⟨p.vars,p.input,p.output,p.label⟩,p.valid⟩ : Panel (Cubic.letters n))
  rw [←readings_range,visible,←index_ker,←index_ker,h]

end
end Br4.Plane

import PlaneContext
import PairSpaces
import PolarOrder

/-! The family of path tests of the manuscript, evaluated on combs
by the line-plane rules. Each reading descends through all contextual
cubics. Its source is the actual multilinear group layer. -/
namespace Br4.Plane
open Tone Finset
variable {n : ℕ}
set_option maxHeartbeats 800000

structure Diagram (n : ℕ) where
  vars : Env
  input : Token
  output : Token
  label : Fin (n+1) → Token
  valid : Good vars (input :: output :: (Cubic.letters n).map label)

def score (P : Diagram n) (w : Cubic.W n) : F :=
  total P.vars (fun c => comb (c P.input) (c P.output) (w.map (c ∘ P.label)))

lemma score_zero (P : Diagram n) (a w b : Cubic.W n)
    (h : (a++w++b).Perm (Cubic.letters n)) :
    ((Marks.shuffles w).map (fun z => score P (a++z++b))).sum = 0 := by
  have g := P.valid.perm (((h.map P.label).cons P.output).cons P.input)
  rw [List.map_append,List.map_append] at g
  have e := context_zero g
  have nd := h.nodup_iff.mpr (List.nodup_cons.mp (Cubic.nod n)).2
  have wd := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1
  let f := fun i : Env => Scalar.onto (fun z => comb (color i P.input) (color i P.output)
    ((a++z++b).map (color i ∘ P.label)))
  rw [Scalar.shuffle_sum w wd]
  have eq : Scalar.onto (fun z => score P (a++z++b)) =
      (fun l m r => ∑ i ∈ P.vars.powerset, f i l m r) := by
    funext l m r
    simp only [f,Scalar.onto,score,total]
    split <;> simp
  rw [eq,Scalar.spread_sum]
  refine Eq.trans (sum_congr rfl ?_) e
  intro i _
  dsimp only [context]
  rw [Scalar.spread_map,Scalar.spread_map]
  apply congrArg (Scalar.spread _)
  funext l m r
  simp [f,Scalar.onto,List.map_map,Function.comp_def]

abbrev Bit := Multiplicative F
def test (P : Diagram n) (w : Cubic.W n) : Bit := Multiplicative.ofAdd (score P w)
theorem allowed (P : Diagram n) : Marks.allowed (Cubic.letters n) (test P) := by
  constructor
  · intro w _
    unfold test
    rw [←ofAdd_add,CharTwo.add_self_eq_zero,ofAdd_zero]
  · intro a w b h
    apply Multiplicative.toAdd.injective
    simpa only [toAdd_prod,List.map_map,Function.comp_def,test,toAdd_ofAdd,toAdd_one]
      using score_zero P a w b h

noncomputable section
def read (P : Diagram n) : Cubic.Space n →* Bit := Classical.choose (Cubic.lift_test _ (allowed P))
lemma on_atom (P : Diagram n) {w : Cubic.W n} (h : w.Perm (Cubic.letters n)) :
    read P (PairSpaces.atom w) = test P w := Classical.choose_spec (Cubic.lift_test _ (allowed P)) w h

def panel (n : ℕ) : Cubic.Space n →* (Diagram n → Bit) where
  toFun v p := read p v
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

def onLayer (h : 1 ≤ n) : Marks.multilinear (n+1) →* (Diagram n → Bit) :=
  (panel n).comp (Cubic.equivalence n h).symm.toMonoidHom

theorem read_layer (h : 1 ≤ n) (p : Diagram n) {l : Cubic.W n}
    (hl : l.Perm (Cubic.letters n)) :
    onLayer h (Cubic.equivalence n h (PairSpaces.atom l)) p = test p l := by
  rw [onLayer,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
  exact on_atom _ hl

abbrev visible (n : ℕ) := (panel n).range
abbrev invisible (n : ℕ) := (panel n).ker

theorem size (h : 1 ≤ n) :
    full (n+1) n = Nat.card (visible n) * Nat.card (invisible n) := by
  rw [Cubic.size _ h,visible,invisible,←Subgroup.index_ker,Subgroup.index_mul_card]

end
end Br4.Plane

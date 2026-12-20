import Burnside.Collect
import Burnside.Reach

/-! A class-six table is input data. All nondefining equations are allowed
unknown residuals. One full-rank system will force those residuals to
vanish at every cutoff from three through six. -/
namespace Burnside.PC
open Binary Subgroup

inductive Name where
  | trivial
  | square (i : Letter)
  | chain (i : Letter) (tail : List Letter)
  deriving Inhabited, DecidableEq

def Name.weight : Name → Nat
  | .trivial => 7
  | .square _ => 2
  | .chain _ l => l.length+1

def Name.word : Name → B 6
  | .trivial => 1
  | .square i => (x i)^2
  | .chain i l => comb x (x i) l

lemma Name.mem (u : Name) (h : u.weight ≥ 3) : u.word ∈ L (B 6) (u.weight-1) := by
  cases u with
  | trivial => exact one_mem _
  | square => simp [weight] at h
  | chain i l =>
    simpa [weight,word] using comb_mem x l (all_zero (x (d:=6) i))

def nominal (a b : Name) (sq : Bool) := a.weight + (if sq then 1 else b.weight)
def lhs (a b : Name) (sq : Bool) :=
  if sq then a.word^2 else bracket a.word b.word

lemma Name.chain_mem (i : Letter) (l : List Letter) :
    (chain i l).word ∈ L (B 6) l.length := by
  simpa [word] using comb_mem x l (all_zero (x (d:=6) i))

lemma Name.nominal_mem (a b : Name) (sq : Bool) (h : nominal a b sq ≥ 3) :
    lhs a b sq ∈ L (B 6) (nominal a b sq - 1) := by
  cases sq with
  | true =>
    simp only [lhs,nominal,if_true,Nat.add_sub_cancel] at *
    cases a with
    | trivial => simp [word]
    | square i => rw [word,←pow_mul,show 2*2=4 by rfl, law]; exact one_mem _
    | chain i l =>
      cases l with
      | nil => simp [weight] at h
      | cons j l =>
        exact down (sq_shift (law 6) l.length (chain_mem i (j::l)))
          (by simp [weight])
  | false =>
    simp only [lhs,nominal,Bool.false_eq_true,if_false]
    cases a with
    | trivial => simp [word,bracket]
    | square i =>
      cases b with
      | trivial => simp [word,bracket]
      | square j =>
        change bracket ((x i)^2) ((x j)^2) ∈ L (B 6) 3
        rw [br_sq]
        have hh : bracket ((x (d:=6) i)^2) (x j) ∈ L (B 6) 2 := by
          rw [←br_swap]
          exact (L _ _).inv_mem (br_y_sq_mem (law 6) (all_zero _) _)
        exact (L _ _).mul_mem (down (sq_shift (law 6) 1 hh) (by decide)) (next_mem hh _)
      | chain j l =>
        rw [←br_swap]
        apply (L _ _).inv_mem
        exact down (br_y_sq_mem (law 6) (chain_mem j l) (x i)) (by simp [weight];omega)
    | chain i l =>
      cases b with
      | trivial => simp [word,bracket]
      | square j =>
        exact down (br_y_sq_mem (law 6) (chain_mem i l) (x j)) (by simp [weight])
      | chain j t =>
        exact down (br_weight (chain_mem i l) (chain_mem j t)) (by simp [weight];omega)

def define (a b : Name) (sq : Bool) : Option Name :=
  if sq then
    match a with
    | .chain u [] => some (.square u)
    | _ => none
  else
    match a,b with
    | .chain u l,.chain v [] => some (.chain u (l++[v]))
    | _,_ => none

lemma define_ok {a b c : Name} {s : Bool} (h : define a b s = some c) :
    lhs a b s = c.word := by
  unfold define at h
  split at h
  · rename_i hs
    subst s
    split at h <;> cases h
    rfl
  · rename_i hs
    split at h <;> cases h
    simp only [lhs,hs,Name.word,comb_append]
    rfl

structure Data where
  machine : Machine
  labels : Array Name
  var : Array (Nat × Nat)
  deriving Inhabited

variable (d : Data)
def name (i : Nat) := d.labels.getD i .trivial
def vals (i : Nat) := (name d i).word
def wt (j i : Nat) := nominal (name d j) (name d i) (j == i)
def head (j i : Nat) := (fetch d.machine.rules j i).rhs
def tag (j i : Nat) := (fetch d.machine.rules j i).tail
def leftSide (j i : Nat) := lhs (name d j) (name d i) (j == i)
def errorWord (j i : Nat) := (val (vals d) (head d j i))⁻¹ * leftSide d j i

def slot (k : Nat) : Nat × Nat := d.var.getD k (0,0)

def validPair (j i : Nat) : Bool :=
  let w := wt d j i
  let h := head d j i
  let t := tag d j i
  if 6 < w then h == [] && t == 0
  else if t == 0 then
    match h with
    | [k] => decide (define (name d j) (name d i) (j==i) = some (name d k))
    | _ => false
  else
    3 ≤ w && h.all (fun b => decide (w ≤ (name d b).weight)) &&
    t == bit t.log2 && t.log2 < d.machine.extras && slot d t.log2 == (j,i)

def valid (d : Data) : Bool :=
  allBelow d.labels.size (fun i => decide (d.machine.old ≤ i → 6 ≤ (name d i).weight)) &&
  allBelow d.machine.old (fun j => allBelow (j+1) fun i => validPair d j i)

def Correct (c : Nat) :=
  ∀ j < d.machine.old, ∀ i ≤ j, errorWord d j i ∈ L (B 6) c

variable {d}

lemma pair_ok (h : valid d = true) {j i} (hj : j < d.machine.old) (hi : i ≤ j) :
    validPair d j i = true :=
  allBelow_spec (allBelow_spec (Bool.and_eq_true_iff.mp h).2 j hj) i (Nat.lt_succ_of_le hi)

lemma outside_ok (h : valid d = true) {i} (hi : d.machine.old ≤ i) :
    vals d i ∈ L (B 6) 5 := by
  have hl : (name d i).weight ≥ 6 := by
    by_cases hn : i < d.labels.size
    · exact of_decide_eq_true (allBelow_spec (Bool.and_eq_true_iff.mp h).1 i hn) hi
    · simp [name,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none_iff.mpr (by omega : d.labels.size ≤ i),Name.weight]
  exact down ((name d i).mem (by omega)) (by omega)

lemma empty_tag (h : valid d = true) {j i} (hj : j < d.machine.old) (hi : i ≤ j)
    (ht : tag d j i = 0) : errorWord d j i ∈ L (B 6) 6 := by
  have e := pair_ok h hj hi
  unfold validPair at e
  simp only [ht,beq_self_eq_true, Bool.and_true,if_true] at e
  split at e
  · rename_i hw
    change 6 < wt d j i at hw
    rw [errorWord,beq_iff_eq.mp e,val_nil,inv_one,one_mul]
    exact down (Name.nominal_mem _ _ _ (show wt d j i ≥ 3 by omega))
      (show 6 ≤ wt d j i - 1 by omega)
  · split at e
    · rename_i k hk
      have ep := define_ok (of_decide_eq_true e)
      unfold errorWord leftSide
      rw [hk,val_cons,val_nil,mul_one,ep]
      simp [vals]
    · contradiction

lemma used_tag (h : valid d = true) {j i} (hj : j < d.machine.old) (hi : i ≤ j)
    (ht : tag d j i ≠ 0) :
    3 ≤ wt d j i ∧ (∀ k ∈ head d j i, wt d j i ≤ (name d k).weight) ∧
    tag d j i = bit (tag d j i).log2 ∧ (tag d j i).log2 < d.machine.extras ∧
    slot d (tag d j i).log2 = (j,i) := by
  have e := pair_ok h hj hi
  unfold validPair at e
  simp only [beq_iff_eq,ht,if_false] at e
  split at e
  · simp [ht] at e
  · simpa [List.all_eq_true,and_assoc] using e

lemma base (h : valid d = true) : Correct d 2 := by
  intro j hj i hi
  by_cases t : tag d j i=0
  · exact down (empty_tag h hj hi t) (by decide)
  obtain ⟨hw,words,_⟩ := used_tag h hj hi t
  unfold errorWord
  refine (L _ _).mul_mem ((L _ _).inv_mem ?_) ?_
  · apply Subgroup.list_prod_mem
    intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    have ha := words _ hk
    exact down ((name d k).mem (by omega)) (by omega)
  · exact down (Name.nominal_mem _ _ _ hw) (show 2 ≤ wt d j i-1 by omega)

end Burnside.PC

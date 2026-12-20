import Burnside.Eliminate
import Burnside.Variation
import Burnside.Orbit

/-! Semantic interpretation on two adjacent central factors. -/
namespace Burnside.High
open Binary

abbrev G := B 6
abbrev Labels := Nat → G

def Q (n : ℕ) (v : Labels) (j : ℕ) := q n (v j)
def Word (v : Labels) (a : ℕ) : G := eval v a

def Represents (n : ℕ) (v : Labels) (m : ℕ) (u : G) := eval (Q n v) m = q n u
def InL (n : ℕ) (v : Labels) := ∀ j, v j ∈ L G n
def Padded (n : ℕ) (v : Labels) := ∀ j, n ≤ j → v j = 1

def letter (i : Nat) : Letter := ⟨i%6, by omega⟩
def col (j : Nat) (t : Letter) := j*6+t.val
def raw (v : Labels) : Labels := fun j => bracket (v (j/6)) (x (letter j))
def app (a : Nat) (t : Letter) : Nat := act (fun i => bit (col i t)) a

variable {n k : Nat} {v w : Labels} {a b : Nat} {u z : G}

@[simp] lemma raw_col (v : Labels) (j : ℕ) (t : Letter) :
    raw v (col j t) = bracket (v j) (x t) := by
  have d : col j t / 6 = j := by unfold col; omega
  have e : letter (col j t) = t := by unfold col letter;ext;simp
  simp [raw,d,e]

lemma InL.lower (hv : InL n v) (h : k ≤ n) : InL k v :=
  fun _ => down (hv _) h

lemma InL.raw (hv : InL n v) : InL (n+1) (High.raw v) :=
  fun _ => next_mem (hv _) _

lemma Padded.raw (h : Padded n v) : Padded (n*6) (High.raw v) := by
  intro j hj
  simp [High.raw,h _ (show n ≤ j/6 by omega),bracket]

lemma binary (hv : InL (n+1) v) : BinaryFamily (Q (n+3) v) := by
  constructor
  · intro i
    rw [Q,← pow_two, ← map_pow, q_kill]
    exact sq_shift (law 6) n (hv i)
  · exact fun i j => q_comm (hv _) (hv _) (by omega)

lemma word_val (n : ℕ) (v : Labels) (b : ℕ) : eval (Q n v) b = q n (Word v b) := by
  unfold Word eval Q
  rw [map_list_prod,List.map_map]; rfl

lemma InL.word (hv : InL n v) (b : Nat) : Word v b ∈ L G n := by
  apply Subgroup.list_prod_mem
  intro a ha
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
  exact hv _

lemma Represents.val (h : Represents n v a u) : q n (Word v a) = q n u :=
  (word_val _ _ _).symm.trans h

lemma Represents.mul (hv : InL (n+1) v) (h : Represents (n+3) v a u)
    (e : Represents (n+3) v b z) : Represents (n+3) v (a ^^^ b) (u*z) := by
  unfold Represents at *
  rw [eval_xor (binary hv),h,e,map_mul]

lemma rep0 (n : ℕ) (v : Labels) : Represents n v 0 1 := by
  simp [Represents]

lemma Represents.change (h : Represents n v a u) (e : q n u = q n z) :
    Represents n v a z := Eq.trans h e

/-- Transporting a binary relation only needs a homomorphism on the section
and preservation of its quotient congruence. -/
structure Operator (k n t : Nat) (φ : G → G) : Prop where
  one : q t (φ 1) = 1
  respects : ∀ {a b}, a ∈ L G k → q n a = q n b → q t (φ a) = q t (φ b)
  mul : ∀ {a b}, a ∈ L G k → b ∈ L G k → q t (φ (a*b)) = q t (φ a) * q t (φ b)

lemma Operator.push {t : ℕ} {φ : G → G} {M : ℕ → ℕ} (op : Operator k n t φ)
    (hv : InL k v) (hw : BinaryFamily (Q t w))
    (ok : ∀ i, Represents t w (M i) (φ (v i)))
    (h : Represents n v a u) : Represents t w (act M a) (φ u) := by
  refine Represents.change (u:=φ (Word v a)) ?_ (op.respects (hv.word _) h.val)
  clear h
  unfold Represents
  rw [eval_act hw]
  have list (l : List Nat) :
      (l.map (fun j => eval (Q t w) (M j))).prod = q t (φ (l.map v).prod) := by
    induction l with
    | nil => exact op.one.symm
    | cons j l ih =>
      have m : (l.map v).prod ∈ L G k := by
        apply Subgroup.list_prod_mem
        intro y hy
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
        exact hv b
      rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,op.mul (hv j) m,ih]
      exact congrArg (· * q t (φ (l.map v).prod)) (ok j)
  exact list (bits a)

lemma idOp (k n : ℕ) : Operator k n n id :=
  ⟨map_one _,fun _ e => e,fun _ _ => map_mul _ _ _⟩

lemma endOp (k n : ℕ) (f : G →* G) : Operator k n n f := by
  refine ⟨by rw [map_one,map_one],fun _ e => preserve f e,?_⟩
  intro a b _ _
  rw [map_mul f,map_mul]

lemma diffOp (i : ℕ) (y : G) :
    Operator (i+1) (i+3) (i+4) (delta (beta y)) := by
  refine ⟨by simp [delta],?_,?_⟩
  · intro a b ha hab
    have e := q_eq.mp hab
    calc
      _ = q (i+4) (delta (beta y) a) * q (i+4) (delta (beta y) (a⁻¹*b)) := by
        rw [q_kill.mpr (fixed_mem (beta_fixed y (i+2)) e),mul_one]
      _ = _ := by rw [← delta_mul (beta_fixed y i) ha e (by omega), mul_inv_cancel_left]
  · intro a b ha hb
    -- At i=0 the commutator weight is exactly the cutoff.
    exact delta_mul (beta_fixed y i) ha hb (by omega)

lemma brOp (i : ℕ) (x : G) : Operator (i+1) (i+3) (i+4) (fun u => bracket u x) := by
  refine ⟨by simp [bracket],fun _ e => q_br_left e (all_zero x) le_rfl,?_⟩
  intro a b ha hb
  rw [br_mul,map_mul,map_mul,map_mul,map_inv,(q_comm hb (next_mem ha x) (by omega)).inv_mul_cancel]

lemma Represents.app (hv : InL (n+1) v) (h : Represents (n+3) v a u) (i : Letter) :
    Represents (n+4) (raw v) (High.app a i) (bracket u (x i)) := by
  apply (brOp n (x i)).push hv (binary hv.raw) _ h
  intro j
  simp only [Represents,eval_bit,Q,raw_col]

end Burnside.High

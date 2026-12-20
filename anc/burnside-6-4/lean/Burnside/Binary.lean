import Burnside.Series

/-! Binary rows on arbitrary elementary abelian sections. The labels are
allowed to be redundant; validity means kernel membership, not dependence
in a conjectured model. -/
namespace Burnside.Binary

def bit (i : Nat) : Nat := 2 ^ i
def strip (x : Nat) := x ^^^ bit x.log2
theorem clear_high {x y : Nat} (hx : x ≠ 0) (hy : y ≠ 0) (h : x.log2=y.log2) :
    x ^^^ y < bit x.log2 := by
  have aux : x ^^^ y < 2^(x.log2+1) :=
    Nat.xor_lt_two_pow (Nat.lt_log2_self) (by rw [h];exact Nat.lt_log2_self)
  by_cases he : x ^^^ y = 0
  · rw [he];exact Nat.pow_pos (by decide)
  have hle := (Nat.log2_lt he).mpr aux
  apply (Nat.log2_lt he).mp
  have hne : (x ^^^ y).log2 ≠ x.log2 := by
    intro e
    have h1 := Nat.testBit_log2 he
    rw [e,Nat.testBit_xor,Nat.testBit_log2 hx,h,Nat.testBit_log2 hy] at h1
    contradiction
  omega

@[simp] theorem log_bit (i) : (bit i).log2 = i := Nat.log2_two_pow
@[simp] theorem bit_pos (i) : 0 < bit i := Nat.pow_pos (by decide)
theorem strip_lt {x : ℕ} (h : x ≠ 0) : strip x < bit x.log2 :=
  clear_high h (bit_pos x.log2).ne' (by rw [log_bit])
theorem strip_decrease {x : ℕ} (h : x ≠ 0) : strip x < x :=
  lt_of_lt_of_le (strip_lt h) (((Nat.log2_eq_iff h).mp rfl).1)

theorem split_bit (x) : x = bit x.log2 ^^^ strip x := by
  unfold strip
  rw [Nat.xor_comm x,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

def bits (n : Nat) : List Nat :=
  if _h : n = 0 then [] else n.log2 :: bits (strip n)
termination_by n
decreasing_by exact strip_decrease _h

@[simp] lemma bits_zero : bits 0 = [] := by rw [bits];simp
lemma bits_ne {n : ℕ} (h : n ≠ 0) : bits n = n.log2 :: bits (strip n) := by
  rw [bits];simp [h]
@[simp] lemma bits_bit (i : ℕ) : bits (bit i) = [i] := by
  rw [bits_ne (bit_pos i).ne'];simp [strip]

lemma bit_bound {i j n : Nat} (hin : i ∈ bits n) (hj : n < bit j) : i<j := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases h : n=0
    · simp [h] at hin
    rw [bits_ne h] at hin
    have b := (Nat.log2_lt h).mpr hj
    rcases List.mem_cons.mp hin with rfl|hm
    · exact b
    · exact lt_trans (ih _ (strip_decrease h) hm (strip_lt h)) b

variable {A : Type*} [Group A]

def eval (f : Nat → A) (v : Nat) := ((bits v).map f).prod

@[simp] lemma eval_zero (f : Nat → A) : eval f 0 = 1 := by simp [eval]
@[simp] lemma eval_bit (f : Nat → A) (i : Nat) : eval f (bit i) = f i := by simp [eval]
lemma eval_strip (f : Nat → A) {v : Nat} (hv : v ≠ 0) :
    eval f v = f v.log2 * eval f (strip v) := by
  simp only [eval,bits_ne hv,List.map_cons,List.prod_cons]

structure BinaryFamily (f : Nat → A) : Prop where
  two : ∀ i, f i * f i = 1
  commute : ∀ i j, Commute (f i) (f j)

lemma eval_comm {f : Nat → A} (h : BinaryFamily f) (x i : Nat) :
    Commute (eval f x) (f i) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : x=0
    · simp [e]
    rw [eval_strip _ e]
    exact (h.commute _ _).mul_left (ih _ (strip_decrease e))

lemma eval_single {f : Nat → A} (h : BinaryFamily f) (i x : Nat) :
    eval f (bit i ^^^ x) = f i * eval f x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hz : x=0
    · simp [hz]
    rcases lt_trichotomy i x.log2 with lt|eq|gt
    · have he : (bit i ^^^ x).testBit x.log2 = true := by
        rw [Nat.testBit_xor,Nat.testBit_log2 hz]
        simp [bit,lt.ne]
      have hn : bit i ^^^ x ≠ 0 := by intro e;simp [e] at he
      have hi : (bit i ^^^ x).log2 = x.log2 := by
        apply (Nat.log2_eq_iff hn).mpr
        constructor
        · by_contra! e; rw [Nat.testBit_lt_two_pow e] at he;contradiction
        · exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide) (by omega : i < x.log2+1))
            Nat.lt_log2_self
      rw [eval_strip _ hn,eval_strip f hz,show strip (bit i ^^^ x)=bit i ^^^ strip x by
          simp only [strip,hi,Nat.xor_assoc],hi,ih _ (strip_decrease hz),(h.commute _ _).left_comm]
    · subst i
      rw [Nat.xor_comm, eval_strip f hz,← mul_assoc,h.two,one_mul];rfl
    · have he : (bit i ^^^ x).testBit i = true := by
        rw [Nat.testBit_xor,Nat.testBit_lt_two_pow ((Nat.log2_lt hz).mp gt)]
        simp [bit]
      have hn : bit i ^^^ x ≠ 0 := by intro e;simp [e] at he
      have hi : (bit i ^^^ x).log2 = i := by
        apply (Nat.log2_eq_iff hn).mpr
        constructor
        · by_contra! e; rw [Nat.testBit_lt_two_pow e] at he;contradiction
        · exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self i))
            ((Nat.log2_lt hz).mp (by omega))
      rw [eval_strip _ hn]
      rw [strip,hi,Nat.xor_comm (bit i) x,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem eval_xor {f : Nat → A} (h : BinaryFamily f) (x y : Nat) :
    eval f (x ^^^ y) = eval f x * eval f y := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : x=0
    · simp [e]
    conv_lhs => rhs; lhs; rw [split_bit x]
    rw [Nat.xor_assoc,eval_single h,ih _ (strip_decrease e),eval_strip _ e,mul_assoc]

/-- Fast sparse linear application, read set bits from high to low. -/
def act (table : Nat → Nat) (x : Nat) : Nat :=
  if _h : x = 0 then 0 else table x.log2 ^^^ act table (strip x)
termination_by x
decreasing_by exact strip_decrease _h

lemma eval_act {f : Nat → A} (h : BinaryFamily f) (T : Nat → Nat) (x : Nat) :
    eval f (act T x) = eval (fun j => eval f (T j)) x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : x=0
    · simp [e,act]
    rw [act, dif_neg e,eval_xor h,ih _ (strip_decrease e)]
    exact (eval_strip (fun j => eval f (T j)) e).symm

end Burnside.Binary

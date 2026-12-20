import Burnside.Data

namespace Burnside.Model
open Binary

/-- Binary strings under xor, with no a priori dimension bound. -/
@[ext] structure XorRow where
  val : Nat

instance : CommGroup XorRow where
  one := ⟨0⟩
  mul a b := ⟨a.val ^^^ b.val⟩
  inv a := a
  mul_assoc a b c := XorRow.ext (Nat.xor_assoc _ _ _)
  one_mul x := XorRow.ext (Nat.zero_xor _)
  mul_one x := XorRow.ext (Nat.xor_zero _)
  inv_mul_cancel x := XorRow.ext (Nat.xor_self _)
  mul_comm a b := XorRow.ext (Nat.xor_comm _ _)

@[simp] lemma XorRow.one : (1 : XorRow).val = 0 := rfl
@[simp] lemma XorRow.mul (a b : XorRow) : (a*b).val = a.val ^^^ b.val := rfl

lemma walk_eq (f : ℕ → ℕ) (x z : Nat) :
    walk f x z = z ^^^ (eval (fun j => XorRow.mk (f j)) x).val := by
  induction x using Nat.strong_induction_on generalizing z with
  | h x ih =>
    by_cases e : x=0
    · simp [e,walk]
    rw [walk,dif_neg e,Nat.shiftLeft_eq,one_mul,eval_strip _ e]
    rw [show x ^^^ 2 ^ x.log2 = strip x from rfl,ih _ (strip_decrease e),XorRow.mul,Nat.xor_assoc]

lemma linear_eq (f : ℕ → ℕ) (x : Nat) :
    linear f x = (eval (fun j => XorRow.mk (f j)) x).val := by
  rw [linear,walk_eq,Nat.zero_xor]

lemma linear_xor (f : ℕ → ℕ) (x y : Nat) :
    linear f (x ^^^ y) = linear f x ^^^ linear f y := by
  have h : BinaryFamily (fun j => XorRow.mk (f j)) :=
    ⟨fun i => XorRow.ext (Nat.xor_self _),fun i j => Commute.all _ _⟩
  rw [linear_eq,eval_xor h,linear_eq,linear_eq,XorRow.mul]

@[simp] lemma linear_zero (f : ℕ → ℕ) : linear f 0 = 0 := by simp [linear_eq]
@[simp] lemma linear_bit (f : ℕ → ℕ) (i) : linear f (bit i) = f i := by simp [linear_eq]

lemma bit_mono {i j : ℕ} (h : i ≤ j) : bit i ≤ bit j := Nat.pow_le_pow_right (by decide) h
lemma bit_strict {i j : ℕ} (h : i < j) : bit i < bit j := Nat.pow_lt_pow_right (by decide) h

lemma ind_mask {n : Nat} {P : Nat → Prop} {v : Nat} (hv : v < bit n)
    (h0 : P 0) (hs : ∀ i<n, P (bit i))
    (ha : ∀ i j, i < bit n → j < bit n → P i → P j → P (i ^^^ j)) : P v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases e : v=0
    · rwa [e]
    have small := (strip_decrease e).trans hv
    have hi := (Nat.log2_lt e).mpr hv
    rw [split_bit v]
    exact ha _ _ (bit_strict hi) small (hs _ hi) (ih _ (strip_decrease e) small)

lemma linear_bound {f : ℕ → ℕ} {n t v : ℕ} (hf : ∀ i < n, f i < bit t)
    (hv : v < bit n) : linear f v < bit t := by
  apply ind_mask (P:=fun x => linear f x < bit t) hv
  · rw [linear_zero];exact bit_pos _
  · simpa using hf
  · intro i j _ _ hi hj
    rw [linear_xor]
    exact Nat.xor_lt_two_pow hi hj

@[ext] structure V (a : ModelData) where
  val : Nat
  bound : val < bit N

variable {a : ModelData}

instance : Finite (V a) :=
  Finite.of_injective (fun z => (⟨z.val,z.bound⟩ : Fin (bit N)))
    (fun _ _ h => V.ext (congrArg Fin.val h))

instance : Add (V a) := ⟨fun u v => ⟨u.val ^^^ v.val,Nat.xor_lt_two_pow u.bound v.bound⟩⟩
instance : Zero (V a) := ⟨⟨0,bit_pos _⟩⟩
instance : Neg (V a) := ⟨id⟩

instance : AddCommGroup (V a) where
  add_assoc a b c := V.ext (Nat.xor_assoc _ _ _)
  add_comm a b := V.ext (Nat.xor_comm _ _)
  zero_add x := V.ext (Nat.zero_xor _)
  add_zero x := V.ext (Nat.xor_zero _)
  neg_add_cancel x := V.ext (Nat.xor_self _)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma V.zero : (0 : V a).val = 0 := rfl
@[simp] lemma V.add (x y : V a) : (x+y).val = x.val ^^^ y.val := rfl
@[simp] lemma V.neg (x : V a) : -x = x := rfl

def basis (a : ModelData) (i : ℕ) (hi : i < N) : V a := ⟨bit i,bit_strict hi⟩

lemma linear_ind {P : V a → Prop} (z : V a) (hz : P 0)
    (hs : ∀ i, ∀ hi : i<N, P (basis a i hi))
    (ha : ∀ u v, P u → P v → P (u+v)) : P z := by
  apply ind_mask (P:=fun x => ∀ h : x < bit N, P ⟨x,h⟩) z.bound _ _ _ z.bound
  · exact fun _ => hz
  · exact fun _ hi _ => hs _ hi
  · exact fun i j hi hj hu hv _ => ha ⟨i,hi⟩ ⟨j,hj⟩ (hu hi) (hv hj)

def extend (a : ModelData) (f : ℕ → ℕ) (hf : ∀ i<N, f i < bit N) : V a →+ V a where
  toFun z := ⟨linear f z.val,linear_bound hf z.bound⟩
  map_zero' := V.ext (linear_zero _)
  map_add' _ _ := V.ext (linear_xor _ _ _)

lemma extend_val (f : ℕ → ℕ) (hf : ∀ i<N, f i < bit N) (v : V a) :
    (extend a f hf v).val = linear f v.val := rfl

@[simp] lemma extend_basis (f : ℕ → ℕ) (hf : ∀ i<N, f i < bit N) (i : Nat) (hi : i<N) :
    (extend a f hf (basis a i hi)).val = f i := linear_bit _ _

end Burnside.Model

import Burnside.Eliminate
import Burnside.Sanov

/-! A literal, fuel-limited collector with central elementary abelian errors.
An exhausted budget supplies no row. Correctness requires no confluence. -/
namespace Burnside.PC
open Binary

abbrev Word := List Nat
abbrev Table (α : Type) := Array (Array α)
def fetch {α : Type} [Inhabited α] (a : Table α) (j i : Nat) :=
  (a.getD j #[]).getD i default

structure Rule where
  rhs : Word
  tail : Nat
  deriving Inhabited

structure Machine where
  old : Nat
  extras : Nat
  rules : Table Rule
  deriving Inhabited

def expand (m : Machine) (j i : ℕ) : Word :=
  let w := (fetch m.rules j i).rhs
  if j == i then w else i :: j :: w

def collect (m : Machine) : Nat → Word → Word → Nat → Option (Word × Nat)
  | 0, _, _, _ => none
  | _+1, [], r, e => some (r,e)
  | k+1, i::w, r, e =>
    if m.old ≤ i then collect m k w r (e ^^^ bit (m.extras + (i-m.old)))
    else match r with
    | [] => collect m k w [i] e
    | j::l =>
      if j < i then collect m k w (i::j::l) e
      else collect m k (expand m j i ++ w) l (e ^^^ (fetch m.rules j i).tail)

def testOverlap (m : Machine) (fuel a b c : Nat) : Nat :=
  if b ≤ a ∧ c ≤ b ∧ a < m.old then
    match collect m fuel (expand m a b ++ [c]) [] (fetch m.rules a b).tail,
          collect m fuel (a :: expand m b c) [] (fetch m.rules b c).tail with
    | some (x,u), some (y,v) => if x == y then u ^^^ v else 0
    | _,_ => 0
  else 0

def testPower (m : Machine) (fuel : Nat) (w : Word) : Nat :=
  match collect m fuel (w ++ w ++ w ++ w) [] 0 with
  | some ([],e) => e
  | _ => 0

variable {A : Type*} [Group A]
def val (names : Nat → A) (w : Word) : A := (w.map names).prod

@[simp] lemma val_nil (v : ℕ → A) : val v [] = 1 := rfl
@[simp] lemma val_cons (v : ℕ → A) (i : ℕ) (l : Word) :
    val v (i::l) = v i * val v l := rfl
@[simp] lemma val_append (v : ℕ → A) (s t : Word) :
    val v (s++t) = val v s * val v t := by simp [val,List.prod_append]
@[simp] lemma val_reverse (v : ℕ → A) (i : ℕ) (w : Word) :
    val v (i::w).reverse = val v w.reverse * v i := by simp

structure TrueTable (m : Machine) (v e : Nat → A) : Prop where
  linear : BinaryFamily e
  cen : ∀ i a, Commute (e i) a
  outside : ∀ i, m.old ≤ i → v i = e (m.extras + (i-m.old))
  pair : ∀ j i, i ≤ j → j < m.old → v j * v i =
    val v (expand m j i) * eval e (fetch m.rules j i).tail

variable {m : Machine} {v e : Nat → A}

lemma TrueTable.central (h : TrueTable m v e) (n : Nat) (a : A) :
    Commute (eval e n) a := by
  unfold eval
  generalize bits n = l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons]
    exact (h.cen i a).mul_left ih

lemma collect_ok (h : TrueTable m v e) {fuel : ℕ} {todo acc out : Word} {b r : Nat}
    (small : ∀ j ∈ acc, j < m.old) (run : collect m fuel todo acc b = some (out,r)) :
    val v acc.reverse * val v todo * eval e b = val v out.reverse * eval e r := by
  induction fuel generalizing todo acc b with
  | zero => simp [collect] at run
  | succ k ih =>
    cases todo with
    | nil =>
      simp only [collect,Option.some.injEq,Prod.mk.injEq] at run
      rcases run with ⟨rfl,rfl⟩
      simp
    | cons i w =>
      rw [collect.eq_def] at run
      simp only at run
      split at run
      · rename_i top
        apply Eq.trans _ (ih small run)
        rw [val_cons,h.outside i top,(h.cen _ (val v w)).eq,eval_xor h.linear]
        rw [(h.central b _).eq];simp only [mul_assoc,eval_bit]
      · rename_i low
        cases acc with
        | nil =>
          apply Eq.trans _ (ih (by simpa using (show i < m.old by omega)) run)
          simp
        | cons j l =>
          simp only at run
          simp only [List.mem_cons,forall_eq_or_imp] at small
          split at run
          · apply Eq.trans _ (ih (by simpa using And.intro (show i < m.old by omega) small) run);simp only [val_reverse,val_cons,mul_assoc]
          · rename_i ge
            apply Eq.trans _ (ih small.2 run)
            rw [val_reverse,val_cons,mul_assoc _ (v j),← mul_assoc (v j),h.pair j i (by omega) small.1,
              val_append,eval_xor h.linear]
            simp only [mul_assoc]
            rw [(h.central (fetch m.rules j i).tail _).left_comm,
              (h.central (fetch m.rules j i).tail _).eq]

lemma power_ok (h : TrueTable m v e) (lawA : ExpFour A) (fuel : ℕ) (w : Word) :
    eval e (testPower m fuel w) = 1 := by
  unfold testPower
  split
  · rename_i u he
    have hh := collect_ok h (by simp) he
    simpa [← mul_assoc,← show val v w ^ 4 = val v w * val v w * val v w * val v w by
      simp [pow_succ], lawA (val v w)] using hh.symm
  · exact eval_zero _

lemma overlap_ok (h : TrueTable m v e) (fuel a b c : Nat) :
    eval e (testOverlap m fuel a b c) = 1 := by
  unfold testOverlap
  split
  · rename_i cond
    split
    · rename_i x u y t h1 h2
      split
      · rename_i eq
        obtain rfl := beq_iff_eq.mp eq
        have l := collect_ok h (by simp) h1
        have r := collect_ok h (by simp) h2
        simp only [List.reverse_nil,val_nil,one_mul,val_append,val_cons,mul_one] at l r
        rw [mul_assoc, (h.central (fetch m.rules a b).tail _).symm.eq, ← mul_assoc,
          ← h.pair a b cond.1 cond.2.2,mul_assoc] at l
        rw [mul_assoc,← h.pair b c cond.2.1 (by omega)] at r
        have same := mul_left_cancel (l.symm.trans r)
        rw [eval_xor h.linear,←same,←eval_xor h.linear,Nat.xor_self,eval_zero]
      · exact eval_zero _
    · exact eval_zero _
  · exact eval_zero _
end Burnside.PC

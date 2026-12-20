import CubicChoices

/-! In the two relevant degrees, a full allocation uses every position
once, or exactly one position twice. The parity of the second case
matches Lemma 13. -/
namespace Br4.Scalar
variable {I : Type*}
set_option maxHeartbeats 1300000

def level (n : ℕ) (f : Test I) : Test I := fun a b c =>
  if a.length+b.length+c.length=n then f a b c else 0

lemma use_exact (w : List I) (f : Test I) :
    useAll w (level w.length f) = spread w f := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    rw [useAll,spread,←ih]
    apply use_congr
    intro a b c m
    have le := m.2
    simp only [level,seven,branch,List.length_cons]
    split_ifs <;> first | rfl | omega | simp_all

def filled (x y z : Bool) : Test I := fun a b c =>
  if (a.isEmpty && !x) || (b.isEmpty && !y) || (c.isEmpty && !z) then 0 else 1

def once : ℕ → Bool → Bool → Bool → F
  | 0, x,y,z => bit (x && y && z)
  | n+1,x,y,z => once n true y z + once n x true z + once n x y true

def double : ℕ → Bool → Bool → Bool → F
  | 0, _,_,_ => 0
  | n+1,x,y,z => double n true y z + double n x true z + double n x y true +
    (once n true true z + once n true y true + once n x true true)

lemma use_once (w : List I) (x y z : Bool) :
    useAll w (level w.length (filled x y z)) = once w.length x y z := by
  induction w generalizing x y z with
  | nil => cases x <;> cases y <;> cases z <;> rfl
  | cons i w ih =>
    rw [useAll,List.length_cons,once,←ih,←ih,←ih,←use_add,←use_add]
    apply use_congr
    intro a b c m
    have le := m.2
    have h : a.length+1+b.length+c.length = w.length+1 ↔ a.length+b.length+c.length=w.length := by omega
    have eq : a.length+(b.length+1)+c.length=w.length+1 ↔ a.length+b.length+c.length=w.length := by omega
    simp only [level,seven,branch,List.length_cons,h,eq,
      if_neg (show a.length+1+(b.length+1)+c.length≠w.length+1 by omega),
      if_neg (show a.length+1+b.length+(c.length+1)≠w.length+1 by omega),
      if_neg (show a.length+(b.length+1)+(c.length+1)≠w.length+1 by omega),
      if_neg (show a.length+1+(b.length+1)+(c.length+1)≠w.length+1 by omega)]
    simp [filled,show a.length+b.length+(c.length+1)=a.length+b.length+c.length+1 by omega]

lemma use_double (w : List I) (x y z : Bool) :
    useAll w (level (w.length+1) (filled x y z)) = double w.length x y z := by
  induction w generalizing x y z with
  | nil => rfl
  | cons i w ih =>
    rw [useAll,List.length_cons,double,←ih,←ih,←ih,←use_once w,←use_once w,←use_once w,
      ←use_add,←use_add,←use_add,←use_add,←use_add]
    apply use_congr
    intro a b c m
    have le := m.2
    simp only [level,seven,branch,List.length_cons]
    let k := a.length+b.length+c.length
    simp only [show a.length+1+b.length+c.length=k+1 by omega,
      show a.length+(b.length+1)+c.length=k+1 by omega,
      show a.length+b.length+(c.length+1)=k+1 by omega,
      show a.length+1+(b.length+1)+c.length=k+2 by omega,
      show a.length+1+b.length+(c.length+1)=k+2 by omega,
      show a.length+(b.length+1)+(c.length+1)=k+2 by omega,
      if_neg (show a.length+1+(b.length+1)+(c.length+1)≠w.length+1+1 by omega)]
    simp [filled,k]

lemma once_double_period (n : ℕ) (hn : 2 ≤ n) :
    ∀ x y z, once (n+2) x y z = once n x y z ∧ double (n+2) x y z = double n x y z := by
  induction hn with
  | refl => decide
  | step h ih =>
    intro x y z
    rw [show _+1+2=_+2+1 from Nat.add_right_comm _ _ _]
    constructor
    · rw [once,(ih _ _ _).1,(ih _ _ _).1,(ih _ _ _).1,once]
    · rw [double,(ih _ _ _).2,(ih _ _ _).2,(ih _ _ _).2,
        (ih _ _ _).1,(ih _ _ _).1,(ih _ _ _).1,double]

theorem parity_counts (n : ℕ) :
    once n false false false = 0 ∧ double n false false false = parity n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sm : n ≤ 4
    · interval_cases n <;> decide
    obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
    obtain ⟨a,b⟩ := once_double_period k (by omega) false false false
    have p := ih k (by omega)
    rw [a,b,p.1,p.2,parity,parity,if_pos (by omega),if_pos (by omega),
      Nat.cast_add,show ((2:ℕ):F)=0 by decide,add_zero]
    exact ⟨rfl,rfl⟩
end Br4.Scalar

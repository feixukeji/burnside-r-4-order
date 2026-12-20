import PassOrdered

/-! Read a full comb including its first variable. Linearity is valid at every position, even the root. -/
namespace Br4.NextMark
open Burnside Forms
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

variable {A C : Type} [Group A] [AddCommGroup C]
variable (e : ExpFour A) (G : Fold.Reading A C)

def score : List (Slot A) → C
  | [] => 0
  | a::w => Fold.value e G a w

lemma score_cons (u : Slot A) (w : List (Slot A)) : score e G (u::w)=Fold.value e G u w := rfl

lemma score_join (a b : Slot A) (t : List (Slot A)) :
    score e G (join e a b::t) = score e G (a::b::t) := rfl

lemma score_mul (s t : List (Slot A)) {j : ℕ} {a b : A} (ha : a∈D A j) (hb : b∈D A j) :
    score e G (s++(⟨j,a*b,(D _ _).mul_mem ha hb⟩ : Slot A)::t)=
      score e G (s++⟨j,a,ha⟩::t)+score e G (s++⟨j,b,hb⟩::t) := by
  cases s with
  | nil => exact congrArg Multiplicative.toAdd ((G.follow e t).mul ha hb)
  | cons u w =>
    simp only [List.cons_append,score_cons,Fold.appendValue]
    rw [Fold.swap e G _ ⟨j,a*b,_⟩,Fold.swap e G _ ⟨j,a,_⟩,Fold.swap e G _ ⟨j,b,_⟩]
    exact congrArg Multiplicative.toAdd ((G.follow e (applyList e u w::t)).mul ha hb)

lemma score_letter (s t : List (Slot A)) (x y : A) :
    score e G (s++letter (x*y)::t) = score e G (s++letter x::t)+score e G (s++letter y::t) :=
  score_mul e G s t (letter x).mem (letter y).mem

lemma score_jac (u a b : Slot A) (s t : List (Slot A)) :
    score e G (u::(s++join e a b::t)) =
      score e G (u::(s++a::b::t)) + score e G (u::(s++b::a::t)) := by
  simp only [score_cons,Fold.appendValue]
  exact Fold.jac _ _ _ _ _ _

def liftWord : List (Slot A) → A
  | [] => 1
  | a::t => feed a.val t

lemma lift_cons (a : Slot A) (w : List (Slot A)) :
    liftWord (a::w)=feed a.val w := rfl

lemma lift_append {w : List (Slot A)} (m : w≠[]) (t : List (Slot A)) :
    liftWord (w++t)=feed (liftWord w) t := by
  cases w with
  | nil => contradiction
  | cons a w => rw [List.cons_append,lift_cons,lift_cons,feed_append]

lemma score_index {w : List (Slot A)} (m : w≠[]) :
    score e G w=(G.run (cost w - 1) (liftWord w)).toAdd := by
  cases w with
  | nil => contradiction
  | cons u w =>
    rw [score_cons,Fold.value,read_idx _ _ _ _ rfl,lift_cons,cost_cons,
      show u.idx+1+cost w-1=u.idx+cost w by omega]
    rfl

end
end Br4.NextMark

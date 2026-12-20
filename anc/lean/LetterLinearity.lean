import MarkFactor

/-! The cross term of the diagonal evaluation at two ordinary slots is the difference operator on the source vector. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

open Burnside
variable [DecidableEq I] {b : A}

omit [DecidableEq I] [Module F C] in
lemma value_mul (a b : A) (w : List (Slot A)) :
    value e G (letter (a*b)) w = value e G (letter a) w + value e G (letter b) w :=
  congrArg Multiplicative.toAdd ((G.follow e w).mul (letter a).mem (letter b).mem)

omit [DecidableEq I] in
lemma root_mul (a b : A) (f : I → Slot A) (v : V I) :
    read e G (letter (a*b)) f v = read e G (letter a) f v + read e G (letter b) f v := by
  induction v using all_ind with
  | z => simp
  | m w => rw [read_wt,read_wt,read_wt,value_mul]
  | a _ _ m n => rw [map_add,map_add,map_add,m,n,add_add_add_comm]

lemma actor_mul (u : Slot A) (f : I → Slot A) (a b : A)
    (nd : l.Nodup) (h : x∈l) (m : v ∈ words l) :
    read e G u (assign f x (letter (a*b))) v =
    read e G u (assign f x (letter a)) v + read e G u (assign f x (letter b)) v := by
  have eq (c : A) : read e G u (assign f x (letter c)) v=
      read e G (letter c) (assign f x u) (rot x v) := by
    rw [reroot e G _ u nd h m,assign_self,show assign (assign f x (letter c)) x u=assign f x u by
      funext i;by_cases z : i=x <;> simp [assign,z]]
  rw [eq,eq,eq,root_mul]

lemma at_original (f : I → Slot A) (z : I) : assign f z (f z)=f := by
  funext i;by_cases h : i=z <;> simp [assign,h]

lemma exchange_at (f : I → Slot A) (d : x≠y) (a b : Slot A) :
    assign (assign f x a) y b=assign (assign f y b) x a := by
  funext i;by_cases k : i=x
  · subst i;simp [assign,d]
  simp [assign,k]

def twice (f : I → Slot A) (x y : I) (a b : A) :=
  assign (assign f x (letter a)) y (letter b)

lemma twice_flip (d : x≠y) (f : I → Slot A) (a b : A) :
    twice f x y a b ∘ Equiv.swap x y = twice f x y b a := by
  funext i
  by_cases p : i=x
  · subst i;simp [twice,assign,d]
  by_cases q : i=y
  · subst i;simp [twice,assign,d]
  simp [twice,assign,Equiv.swap_apply_of_ne_of_ne p q,p,q]

lemma twice_mul (u : Slot A) (f : I → Slot A) (a b : A) (p : Pair x y l)
    (m : v ∈ words l) :
    read e G u (twice f x y (a*b) (a*b)) v =
    read e G u (twice f x y a a) v + read e G u (twice f x y b b) v +
    read e G u (twice f x y a b) (diff x y v) := by
  have k (r : A) :
      read e G u (twice f x y (a*b) r) v =
      read e G u (twice f x y a r) v + read e G u (twice f x y b r) v := by
    simp only [twice,exchange_at _ p.ne]
    exact actor_mul e G _ _ _ _ p.nd p.left m
  rw [diff_eq,map_add,tau,read_rename,twice_flip p.ne]
  have d : read e G u (twice f x y (a*b) (a*b)) v =
      read e G u (twice f x y (a*b) a) v + read e G u (twice f x y (a*b) b) v :=
    actor_mul e G _ _ _ _ p.nd p.right m
  rw [d,k,k];ac_rfl

end
end Br4.Fold

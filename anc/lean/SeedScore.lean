import SeedSweep

/-! The scan gives the comparison statistic for each individual
allocation. No assumption on the total number of ordinary actors. -/
namespace Br4.Cyclic.Scan
open Compare LV
variable {I : Type} [DecidableEq I] {p : I → ℕ} {a b x d y : I} {s t u w o : List I}
set_option maxHeartbeats 1400000

omit [DecidableEq I] in
lemma finish_cut (ha : asc p (a::s)) (hb : asc p (y::t)) (hc : asc p (u++[d])) :
    1 + sweep p a d ((y::t)++u) = value (record p (a::s) (y::t) (u++[d])) := by
  have l : lower p u d := fun i m => (List.pairwise_append.mp hc).2.2 i m d (by simp)
  have e : seen (u++[d])=true := by cases u <;> rfl
  have t' : seen (u++[d]).tail=seen u := by cases u with
    | nil => rfl
    | cons a v => cases v <;> rfl
  rw [record,value,e,t',show seen (a::s)=true from rfl,show seen (y::t)=true from rfl]
  simp only [Bool.and_true,ite_true,late_first ha l]
  split
  · rename_i hi
    rw [sweep_high ha hi l hb,cost]
    have h : ((u++[d]).tail.map fun _ => (1:F)).sum=(u.map fun _ => (1:F)).sum := by
      have k : (u++[d]).tail.length=u.length := by simp
      simp only [List.map_const',k]
    rw [h];rfl
  rename_i lo
  rw [sweep_low (le_of_not_gt lo) l hb]

lemma score (order : o.Pairwise (fun x y => p x > p y)) (nd : o.Nodup)
    (ha : asc p ((a::s)++[b,x])) (hb : asc p (y::t)) (hc : asc p (u++[d]))
    (xy : p y < p x) (xd : p d < p x)
    (q : ((a::s)++[b,x]++(y::t)++(u++[d])).Perm o) :
    compL o ((a::s)++[b,x]++(y::t)++(u++[d])) =
      value (record p (a::s) (y::t) (u++[d])) := by
  have m : asc p (a::s) := (List.pairwise_append.mp ha).1
  have ex : p a < p x := (List.pairwise_append.mp ha).2.2 a List.mem_cons_self x (by simp)
  have k : ((a::s)++[b,x]++(y::t)++(u++[d])) =
      a::(s++b::x::((y::t)++u))++[d] := by simp
  rw [k] at q ⊢
  rw [eval_L o order nd q,peel (s:=s) (b:=b) (x:=x) ha,List.cons_append,sweep_step,
    show wins p a x y d=1 by rw [wins,if_pos (by omega)],←List.cons_append]
  exact finish_cut m hb hc

omit [DecidableEq I] in
lemma spread_order (w : List I) (f g : Scalar.Test I)
    (h : ∀ a b c, a.Sublist w → b.Sublist w → c.Sublist w → (a++b++c).Perm w →
      f a b c=g a b c) :
    Scalar.spread w f=Scalar.spread w g := by
  induction w generalizing f g with
  | nil => exact h [] [] [] (.refl _) (.refl _) (.refl _) (.refl _)
  | cons i w ih =>
    rw [Scalar.spread,Scalar.spread]
    apply ih
    intro a b c A B C q
    have x : (i::a++b++c).Perm (i::w) := q.cons _
    have y : (a++i::b++c).Perm (i::w) :=
      ((List.perm_middle (a:=i) (l₁:=a) (l₂:=b)).append_right c).trans x
    have z : (a++b++i::c).Perm (i::w) := List.perm_middle.trans (q.cons _)
    unfold Scalar.branch
    rw [h _ _ _ (A.cons₂ _) (B.cons _) (C.cons _) x,
      h _ _ _ (A.cons _) (B.cons₂ _) (C.cons _) y,h _ _ _ (A.cons _) (B.cons _) (C.cons₂ _) z]

end Br4.Cyclic.Scan

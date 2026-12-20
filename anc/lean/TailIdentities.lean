import EngelTails

namespace Br4.Engel
open Burnside Subgroup Graded Marks
variable {r n : ℕ} {a b c d e f : Fin r} {s w t : W r}
set_option maxHeartbeats 800000

abbrev named (a b c : Fin r) (s : W r) := Laws.T (x a) (x b) (x c) (s.map x)

lemma bridge (a b c : Fin r) (s : W r) :
    q (3+s.length+1) (item a b c s) = q (3+s.length+1) (named a b c s) := by
  have m (u v w : Fin r) : term (x b) (x u) (x v) (x w) ∈ L (B r) 3 :=
    next_mem (next_mem (br_base _ _) _) _
  unfold item basic triple
  rw [act_mul_mod x s ((L _ _).mul_mem (m a a c) (m a c a)) (m c a a) rfl,
    act_mul_mod x s (m a a c) (m a c a) rfl]
  simp only [named,Laws.T,List.foldl_append,List.foldl_map,map_mul]
  rfl

lemma lift_pair (p : s.length=w.length) (eq : 3+(s++t).length=n)
    (h : named a b c s * named d e f w ∈ L (B r) (3+s.length+1)) :
    value n a b c (s++t) = value n d e f (w++t) := by
  have z := value_exp d e f (t:=w) rfl
  have b1 := bridge a b c s
  have b2 := bridge d e f w
  unfold value at z
  rw [←p] at z b2
  rw [←q_kill,map_mul,←b1,←b2] at h
  have y := mul_right_cancel (h.trans z.symm)
  have m := act_congr x t y
  rw [List.length_append] at eq
  rw [show 3+s.length+1+t.length=n+1 by omega] at m
  unfold value item
  rw [act_append,act_append]
  exact m

lemma lift_zero (eq : 3+(s++t).length=n)
    (h : named a b c s ∈ L (B r) (3+s.length+1)) :
    value n a b c (s++t) = 1 := by
  have z : q (3+s.length+1) (item a b c s) = q (3+s.length+1) 1 := by
    rw [bridge,q_kill.mpr h,map_one]
  have m := act_congr x t z
  rw [List.length_append] at eq
  rw [show 3+s.length+1+t.length=n+1 by omega,act_one,map_one] at m
  unfold value item
  rw [act_append];exact m

lemma symm_last (a b c : Fin r) (eq : 3+t.length=n) :
    value n a b c t = value n a c b t :=
  lift_pair (s:=[]) (w:=[]) (t:=t) rfl eq
    (Laws.short_laws (law r) (x a) (x b) (x c) 1).2.1

lemma same_last (a b : Fin r) (eq : 3+t.length=n) : value n a b b t = 1 :=
  lift_zero (s:=[]) (t:=t) eq (Laws.short_laws (law r) (x a) (x b) 1 1).2.2.1

lemma switch_first (a b c d : Fin r) (eq : 3+(d::t).length=n) :
    value n a b c (d::t) = value n d b c (a::t) :=
  lift_pair (s:=[d]) (w:=[a]) (t:=t) rfl eq
    (Laws.short_laws (law r) (x a) (x b) (x c) (x d)).2.2.2.2.1

lemma repeat_second (a b c : Fin r) (eq : 3+(b::t).length=n) :
    value n a b c (b::t) = value n b b c (a::t) := by
  have m : value n a b c (b::t) = value n b c b (a::t) :=
    lift_pair (s:=[b]) (w:=[a]) (t:=t) rfl eq
      (Laws.short_laws (law r) (x a) (x b) (x c) 1).2.2.2.2.2.1
  exact m.trans (symm_last b c b eq)

lemma kill_first (a b c d : Fin r) (eq : 3+(a::d::t).length=n) :
    value n a b c (a::d::t) = 1 :=
  lift_zero (s:=[a,d]) (t:=t) eq
    (Laws.short_laws (law r) (x a) (x b) (x c) (x d)).2.2.2.2.2.2.1

lemma kill_last (a b c : Fin r) (eq : 3+(c::b::t).length=n) :
    value n a a c (c::b::t) = 1 :=
  lift_zero (s:=[c,b]) (t:=t) eq
    (Laws.short_laws (law r) (x a) (x b) (x c) 1).2.2.2.2.2.2.2.1

lemma switch_last (a b c d : Fin r) (eq : 3+(b::d::t).length=n) :
    value n a a c (b::d::t) = value n a a b (c::d::t) :=
  lift_pair (s:=[b,d]) (w:=[c,d]) (t:=t) rfl eq
    (Laws.short_laws (law r) (x a) (x b) (x c) (x d)).2.2.2.2.2.2.2.2.2

end Br4.Engel

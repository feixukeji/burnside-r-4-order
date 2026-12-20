import WitnessLeading
import Proposition12

namespace Br4.Witness.Setup
open Burnside Scalar Subgroup
variable {r s n : ℕ} (p : Setup s r) {g : Pair r}
set_option maxHeartbeats 800000

def hom := lift (Pair.exponent r) p.letter
def descend : Engel.Q s (r+1) →* Pair r :=
  QuotientGroup.lift _ p.hom (fun _ hu => MonoidHom.mem_ker.mpr (stop (map_L _ hu)))
def observe (v : Engel.Q s (r+1)) : F := (p.descend v).tr.val []

lemma high {v : Engel.Q s (r+1)} (h : v ∈ layer s (r+1)) :
    Filter (r+1) (p.descend v) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact filtered (map_L p.hom hx)

lemma observe_mul {u v : Engel.Q s (r+1)}
    (hu : u ∈ layer s (r+1)) (hv : v ∈ layer s (r+1)) :
    p.observe (u*v) = p.observe u + p.observe v := by
  unfold observe
  rw [map_mul,tr_prod (p.high hu) (p.high hv),add_comm]
  rfl

def read (S : Subgroup (Engel.Q s (r+1))) (h : S ≤ layer s (r+1)) :
    S →* Multiplicative F where
  toFun v := Multiplicative.ofAdd (p.observe v.val)
  map_one' := by
    change Multiplicative.ofAdd (p.observe 1) = 1
    rw [observe,map_one];rfl
  map_mul' a b := congrArg Multiplicative.ofAdd (p.observe_mul (h a.property) (h b.property))

lemma chain (a : Filter n g) (b : Fast n g) (t : Letters s) (w : Letters r)
    (hw : n+t.length+w.length=r+1) :
    (Marks.act p.letter g t).tr.val w =
      if t.all p.live then g.tr.val (t.map p.label ++ w) else 0 := by
  induction t generalizing n g w with
  | nil => rfl
  | cons i l ih =>
    rw [List.length_cons] at hw
    rw [Marks.act_cons,ih (a.next _) (p.fast_step b i) w (by omega),
        p.next_value a b _ _ (by simp;omega),List.all_cons,List.map_cons,List.cons_append]
    cases p.live i <;> cases l.all p.live <;> rfl

/-- A single full-weight comb is read on the first two letters. -/
def eval (i j : Fin s) (t : Letters s) : F :=
  if t.all p.live then p.translate i j (t.map p.label) + p.translate j i (t.map p.label) else 0

lemma eval_ok (i j : Fin s) (t : Letters s) (ht : t.length=r) :
    p.observe (q (r+2) (Marks.act x (bracket (x i) (x j)) t)) = p.eval i j t := by
  change (p.hom (Marks.act x (bracket (x i) (x j)) t)).tr.val [] = _
  have e : ⇑p.hom ∘ x = p.letter := funext (lift_x _ _)
  rw [Marks.act_map,e,br_map,show p.hom (x i) = p.letter i from lift_x _ _ _,
      show p.hom (x j) = p.letter j from lift_x _ _ _,
      p.chain ((Filter.all _).next _) (p.fast_pair i j) _ _ (by simp [ht,add_comm]),
      List.append_nil,p.at_pair i j _ (by simp [ht]),eval]

lemma eval_three (i j k l : Fin s) (t : Letters s) (ht : 2+t.length=r) :
    p.observe (q (r+2) (Marks.act x (Marks.term (x i) (x j) (x k) (x l)) t)) =
      p.eval i j (k::l::t) :=
  by
    have z := p.eval_ok i j (k::l::t) (by simp;omega)
    rw [Marks.act_cons,Marks.act_cons] at z
    exact z

lemma eval_item (a b c : Fin s) (t : Letters s) (ht : 2+t.length=r) :
    p.observe (Engel.value (r+1) a b c t) =
      p.eval b a (a::c::t) + p.eval b a (c::a::t) + p.eval b c (a::a::t) := by
  let term (i j k : Fin s) := Marks.term (x b) (x i) (x j) (x k)
  have m (i j k : Fin s) : term i j k ∈ L (B s) 3 :=
    next_mem (next_mem (br_base _ _) _) _
  have e : r+2=3+t.length+1 := by omega
  have d (i j k : Fin s) : q (r+2) (Marks.act x (term i j k) t) ∈ layer s (r+1) :=
    mem_map_of_mem _ (down (Marks.act_weight x t (m _ _ _)) (by omega))
  unfold Engel.value Engel.item Engel.basic Graded.triple
  rw [Marks.act_mul_mod x t ((L _ _).mul_mem (m a a c) (m a c a)) (m c a a) e,
    Marks.act_mul_mod x t (m a a c) (m a c a) e,
    p.observe_mul ((layer _ _).mul_mem (d a a c) (d a c a)) (d c a a),
    p.observe_mul (d a a c) (d a c a)]
  exact congrArg₂ (·+·) (congrArg₂ (·+·) (p.eval_three b a a c _ ht)
    (p.eval_three b a c a _ ht)) (p.eval_three b c a a _ ht)

end Br4.Witness.Setup

import StarPrecision
import Substitution

/-! A direct check of the elementary bracket insertion in Proposition 27.
We work one degree beyond the homogeneous Jacobi identity. -/
namespace Br4.Star
open Burnside Burnside.High Burnside.PC Burnside.Binary Burnside.Seed Subgroup

set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

def expression {A : Type*} [Group A] (u l H : A) :=
  bracket (bracket (bracket u H) l) l *
  bracket (bracket (bracket u l) H) l *
  bracket (bracket (bracket u l) l) H

def P : G := bracket (bracket (x 1) (x 0)) (x 2)
def testWord : G := expression P (x 3) (bracket (x 4) (x 5))

variable {d : Data}
lemma start0 (h : named d) (b : BaseData d) :
    Represents 4 (three.words d) seed0 (adjusted P (x 4) (x 5)) := by
  obtain ⟨p,a,c,_⟩ := h
  have B := binary (Window.mem (by decide) b.mem_three)
  rw [Represents,seed0,eval_xor B,eval_xor B,eval_bit,eval_bit,eval_bit,
    Q,Q,Q,Window.at_loc (by decide : 282 < three.size),
    Window.at_loc (by decide : 15 < three.size),Window.at_loc (by decide : 16 < three.size),
    vals,vals,vals,p,a,c,adjusted,map_mul,map_mul]
  rfl

lemma start1 (h : named d) (b : BaseData d) :
    Represents 5 (four.words d) seed1 (adjusted (bracket P (x 3)) (x 4) (x 5)) := by
  obtain ⟨_,_,_,p,a,c,_⟩ := h
  have B := binary (Window.mem (by decide) b.mem_four)
  rw [Represents,seed1,eval_xor B,eval_xor B,eval_bit,eval_bit,eval_bit,
    Q,Q,Q,Window.at_loc (by decide : 833 < four.size),
    Window.at_loc (by decide : 78 < four.size),Window.at_loc (by decide : 79 < four.size),
    vals,vals,vals,p,a,c,adjusted,map_mul,map_mul]
  rfl

lemma start2 (h : named d) (b : BaseData d) :
    Represents 6 (five.words d) seed2
      (adjusted (bracket (bracket P (x 3)) (x 3)) (x 4) (x 5)) := by
  obtain ⟨_,_,_,_,_,_,p,a,c⟩ := h
  have B := binary (Window.mem (by decide) b.mem_five)
  rw [Represents,seed2,eval_xor B,eval_xor B,eval_bit,eval_bit,eval_bit,
    Q,Q,Q,Window.at_loc (by decide : 1526 < five.size),
    Window.at_loc (by decide : 248 < five.size),Window.at_loc (by decide : 249 < five.size),
    vals,vals,vals,p,a,c,adjusted,map_mul,map_mul]
  rfl

lemma advance {k t : ℕ} {s : Layer} {v w : Labels} (h : Valid k s v w)
    (hi : iterate k s (t+1) = true) :
    Valid (k+1) (next k s) w (High.select (finish s.system) w) ∧
      iterate (k+1) (next k s) t = true := by
  rw [iterate] at hi
  simp only [Bool.and_eq_true_iff] at hi
  exact ⟨h.advance (h.checked hi.1.2),hi.2⟩

lemma certify (b : BaseData d) (steps : iterate 1 (start d) 11 = true) (ok : test d = true) :
    testWord ∈ L G 8 := by
  simp only [test,readings,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at ok
  have p : P ∈ L G 2 := next_mem (br_base _ _) _
  have p1 := next_mem p (x 3)
  have p2 := next_mem p1 (x 3)
  have h4 := valid_init b
  have h5 := valid_start b
  obtain ⟨h6,rest⟩ := advance h5 steps
  obtain ⟨h7,_⟩ := advance h6 rest
  have t0 := push_ok h7 (push_ok h6 (pair_ok h4 h5 p (start0 ok.1 b)) 3) 3
  have t1 := push_ok h7 (pair_ok h5 h6 p1 (start1 ok.1 b)) 3
  have t2 := pair_ok h6 h7 p2 (start2 ok.1 b)
  have sum := (t0.mul h7.hw t1).mul h7.hw t2
  rw [ok.2] at sum
  exact q_kill.mp (sum.symm.trans (eval_zero _))

lemma full : testWord ∈ joint 6 := by
  intro j hj
  have z (u : G) : bracket 1 u = 1 := by simp [bracket]
  have t (u : G) : bracket u 1 = 1 := by simp [bracket]
  simp only [testWord,expression,P,erase,br_map,map_mul,subst_x]
  interval_cases j <;> simp (config := {decide := true}) only [if_true,if_false,z,t,one_mul]

variable {A : Type*} [Group A]
def args (a b c l d e : A) (i : Fin 6) :=
  if i=1 then a else if i=0 then b else if i=2 then c else if i=3 then l else if i=4 then d else e

def wt (p j : ℕ) := if j=1 then p else 0

lemma move (h : testWord ∈ L G 8) (lawA : ExpFour A) {a : A} {p : ℕ} (ha : a ∈ L A p)
    (b c l d e : A) :
    expression (bracket (bracket a b) c) l (bracket d e) ∈ L A (8+p) := by
  let f := lift lawA (args a b c l d e)
  have hw : hasWeights (wt p) f := by
    intro j
    simp only [f,lift_x]
    by_cases eq : j = 1
    · subst j; exact ha
    rw [wt,if_neg (show j.val ≠ 1 by omega)]
    exact mem_top _
  have v := weighted hw full h
  rw [show (∑ j ∈ Finset.range 6, wt p j) = p by simp [wt]] at v
  simp only [f,testWord,expression,P,map_mul,br_map,lift_x] at v
  exact v

end Br4.Star

import Burnside.Projection

namespace Burnside.Seed
open Binary High PC

variable {d : Data}

/-- Through class five all residuals in the auxiliary collector disappear.
If the fuel runs out, norm returns its input unchanged. -/
lemma norm_ok (hv : valid d = true) (hc : Correct d 6) (l : PC.Word) :
    q 5 (val (vals d) (norm d l)) = q 5 (val (vals d) l) := by
  have prev : Correct d 4 := fun j hj i hi => down (hc j hj i hi) (by decide)
  have tab := true_table hv prev (by decide) (by decide)
  have zero (i : Nat) : residual d 4 i = 1 := by
    unfold residual
    split
    · dsimp only
      split
      · rename_i e
        exact q_kill.mpr (down (hc _ e.1 _ e.2) (by decide))
      · rfl
    · exact q_kill.mpr (outside_ok hv (by omega))
  unfold norm
  split
  · rfl
  · rename_i r e h
    have he := collect_ok tab (by simp) h
    have er : eval (residual d 4) e = 1 := by simp [eval,funext zero]
    rw [List.reverse_nil, val_nil,one_mul,eval_zero,mul_one,er,mul_one] at he
    unfold value at he
    rw [val_map,val_map] at he
    exact he.symm

lemma cube_ok (u : PC.Word) :
    val (vals d) (cube u) = (val (vals d) u)⁻¹ := by
  rw [inv_cube (law 6)]
  simp [cube,pow_succ,mul_assoc]

def Acts (d : Data) (m : Letter → PC.Word) (f : G →* G) :=
  ∀ i, val (vals d) (m i) = f (x i)

variable {m : Letter → PC.Word} {f : G →* G}

lemma scan_ok (hv : valid d = true) (hc : Correct d 6) (hm : Acts d m f)
    (l : List Letter) {u : PC.Word} {a : G} (hu : q 5 (val (vals d) u) = q 5 (f a)) :
    q 5 (val (vals d) (scan d m u l)) = q 5 (f (comb x a l)) := by
  induction l generalizing a u with
  | nil => exact hu
  | cons j l ih =>
    apply ih (a:=bracket a (x j))
    rw [norm_ok hv hc]
    simp only [val_append,cube_ok,hm j,bracket,map_mul,map_inv,hu]

lemma change_ok (hv : valid d = true) (hc : Correct d 6) (hm : Acts d m f) (z : Name) :
    q 5 (val (vals d) (changeName d m z)) = q 5 (f z.word) := by
  cases z with
  | trivial => simp [changeName,Name.word]
  | square i => simp [changeName,Name.word,hm i,pow_two]
  | chain i l => exact scan_ok hv hc hm l (congrArg _ (hm i))

lemma move_ok (letters : Letters d) (op : Op) : Acts d (moveWord op) (substOp op) := by
  intro i
  rw [substOp,subst_x]
  cases op with
  | cycle => simp [moveWord,move,letters.vals]
  | delete =>
    by_cases e : i=0 <;> simp [moveWord,move,e,letters.vals]
  | shear =>
    by_cases e : i=0
    · rw [moveWord,if_pos e,move,if_pos e]
      change val (vals d) [(0 : Letter).val,(1 : Letter).val] = _
      simp only [val_cons,val_nil,letters.vals,mul_one]
    · simp [moveWord,move,e,letters.vals]

lemma beta_ok (letters : Letters d) (y : Y) : Acts d (betaWord y) (beta (byY y)) := by
  intro i
  rw [beta,subst_x,betaWord]
  by_cases e : i=0
  · rw [if_pos e,if_pos e,e]
    change val (vals d) [(0 : Letter).val,(byYIndex y).val,(byYIndex y).val] = _
    simp only [val_cons,val_nil,letters.vals,mul_one,byY,pow_two]
  · simp only [if_neg e,val_cons,val_nil,letters.vals,mul_one]

lemma diff_ok (letters : Letters d) (hv : valid d = true) (hc : Correct d 6)
    (y : Y) {i : Nat} (hi : i < three.size) :
    q 5 (val (vals d) (difference d y i)) =
      q 5 (delta (beta (byY y)) (three.words d i)) := by
  rw [Window.at_loc hi]
  change q 5 (val (vals d) (norm d (cube [three.loc i] ++ _))) = _
  rw [norm_ok hv hc,val_append,cube_ok,map_mul,change_ok hv hc (beta_ok letters y)]
  simp [delta, vals]

end Burnside.Seed

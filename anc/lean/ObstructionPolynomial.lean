import JoinSelect

/-! The ten-term polynomial of the consecutive insertion calculation.
Here we need its identity in the ordinary presentation modulo S.
The common full cubic is kept separately via j. -/
namespace Br4.LV
noncomputable section
variable {I : Type} [DecidableEq I] {x y z t : I} {w : List I}
set_option maxHeartbeats 1800000

def shortP (n z t a : V I) :=
    n⊙z⊙a⊙t + n⊙a⊙z⊙t + z⊙t⊙a⊙n + z⊙a⊙t⊙n + t⊙n⊙a⊙z + t⊙a⊙n⊙z

def extraP (n z t a : V I) :=
    n⊙t⊙(a⊙z⊙a) + z⊙n⊙t⊙(a⊙a) + (a⊙z⊙a)⊙t⊙n + (a⊙a)⊙t⊙n⊙z

def obstruction (n : V I) (z t : I) (w : List I) :=
  shortP n (wt [z]) (wt [t]) (inc w) + extraP n (wt [z]) (wt [t]) (inc w)

def witness (x z t : I) (w : List I) := select (x::(w++[t,z])) (obstruction (wt [x]) z t w)

lemma obstruction_j (h : TwoNew x y (w++[t,z])) :
    j x y (obstruction (wt [x]) z t w) = obstruction (wt [x,y]) z t w := by
  have n : x∉w++[t,z] := h.fresh.left
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at n
  have g : j x y (wt [x]) = wt [x,y] := by rw [j_wt,expand_cons];rfl
  have a : j x y (wt [z]) = wt [z] := j_away (by simp [n.2.2]) y (word _)
  have b : j x y (wt [t]) = wt [t] := j_away (by simp [n.2.1]) y (word _)
  simp only [obstruction,shortP,extraP,map_add (j _ _),j_mul,g,a,b,j_inc _ n.1]

lemma witness_mem (x z t : I) (w : List I) : witness x z t w ∈ words (x::(w++[t,z])) :=
  select_mem _ _

lemma witness_j (h : TwoNew x y (w++[t,z])) :
    j x y (witness x z t w) = select (x::y::(w++[t,z])) (obstruction (wt [x,y]) z t w) := by
  rw [witness,h.insert.select_j,obstruction_j h,select_perm (List.Perm.swap _ _ _)]

end
end Br4.LV
namespace Br4.Patch
open LV
noncomputable section
variable {I : Type} [DecidableEq I] {x y z t : I} {w : List I}
set_option maxHeartbeats 2500000

lemma polynomial_eval (x y z t : I) (w : List I) (f : Reading I) :
    (polynomial.map (val (code x y z [t] w) f)).sum =
      evaluate f (obstruction (wt [x,y]) z t w) := by
  have rx : code x y z [t] w X=[x] := rfl
  have ry : code x y z [t] w Y=[y] := rfl
  have rz : code x y z [t] w Z=[z] := rfl
  have rt : code x y z [t] w T=[t] := rfl
  have ra : code x y z [t] w A=w := rfl
  simp only [polynomial,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,val_poly,
    poly_cons,poly_nil,mul_nil,rx,ry,rz,rt,ra,inc_one,obstruction,shortP,extraP,
    show wt [x,y]=wt [x]⊙wt [y] by rw [wt_wt];rfl,
    LV.mul_assoc,map_add (evaluate f),_root_.add_assoc]

lemma Policy.modified_identity {f : Reading I} (h : Policy x y false f)
    (a : z≠x) (b : z≠y) (g : Block.Apart x y w) (c : t≠x) (d : t≠y) :
    evaluate f (finalPart w t (wt [x,z,y])) + evaluate f (finalPart w t (wt [x,y,z])) +
      evaluate f (finalPart w t (wt [z,x,y])) +
      evaluate f (obstruction (wt [x,y]) z t w) = 0 := by
  have k := (h.four a b g t c d).verified mod_ok
  have rx : code x y z [t] w X=[x] := rfl
  have ry : code x y z [t] w Y=[y] := rfl
  have rz : code x y z [t] w Z=[z] := rfl
  have rt : code x y z [t] w T=[t] := rfl
  have ra : code x y z [t] w A=w := rfl
  rw [modifiedTerms,List.map_append,List.sum_append,List.map_append,List.sum_append,
    List.map_append,List.sum_append,exchange_val,exchange_val,exchange_val,polynomial_eval] at k
  simp only [poly_cons,poly_nil,mul_nil,rx,ry,rz,rt,ra,inc_one,wt_wt,List.singleton_append] at k
  exact k

end
end Br4.Patch

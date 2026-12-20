import OddCorrection
import Pell

/-! Unconditional Pell lower bound on the dimension detected by path
readings. The size parameter in b is one more than the actor count. -/
namespace Br4.Plane
open Tone Port Subgroup
noncomputable section
variable {I : Type} [DecidableEq I]
set_option maxHeartbeats 1000000

def edge (x : I) (l : List I) (h : (x::l).Nodup) : Vector (x::l) →* Bit := by
  have g : Fresh tip (actor x) (basePoint::l.map actor) :=
    ⟨by simp,by simp,by simp [(List.nodup_cons.mp h).1],
    by simp [((List.nodup_cons.mp h).2.map (f:=@actor I) (by intro i j m;exact actor.inj m))]⟩
  exact coord (l:=x::l) (g.two.perm ((List.perm_middle (l₁:=[tip,actor x])).symm.map _))

lemma edge_on (x : I) (l : List I) (h : (x::l).Nodup) :
    edge x l h (column _ (x::l)) = Multiplicative.ofAdd 1 := by
  unfold edge
  rw [coord_col]
  let f := color ∅ ∘ fixed tip (actor x)
  have u : l.map (f ∘ actor) = List.replicate l.length axis := by
    rw [←List.map_const']
    apply List.map_congr_left
    intro i hi
    have ne : i ≠ x := fun e => (List.nodup_cons.mp h).1 (e ▸ hi)
    simp [f,fixed,put,ne]
  simp only [total,Finset.powerset_empty,Finset.sum_singleton,event,List.map_cons]
  change Multiplicative.ofAdd (comb (f basePoint) (f tip) (f (actor x) :: l.map (f ∘ actor))) = _
  rw [show f (actor x) = t by simp [f,fixed,put,plane,shade],
      show f basePoint = axis by rfl,show f tip = p by rfl]
  have k (n : ℕ) : (List.replicate n axis).foldl bracket t = t := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  rw [u,comb,List.foldl_cons,show bracket axis t=t by rfl,k]
  rfl

lemma edge_off (x y : I) (h : [x,y].Nodup) :
    edge x [y] h (column _ [y,x]) = 1 := by
  unfold edge
  rw [coord_col]
  have ne : y≠x := Ne.symm (by simpa using h)
  simp [total,event,fixed,put,ne,comb,bracket,dot]

lemma one_actor (x : I) : 2 ≤ Nat.card (span [x]) := by
  have proper : (⊥ : Subgroup _) < span [x] := by
    apply lt_of_le_not_ge bot_le
    intro s
    have m := mem_bot.mp (s (word_of (List.Perm.refl [x])))
    have e := edge_on x [] (by simp)
    rw [m,map_one] at e
    exact absurd e (by decide)
  simpa using proper_double proper

lemma two_actors (x y : I) (h : [x,y].Nodup) : 4 ≤ Nat.card (span [x,y]) := by
  let f := edge x [y] h
  let S := f.ker ⊓ span [x,y]
  have a : S < span [x,y] := by
    refine lt_of_le_not_ge inf_le_right ?_
    intro m
    have z : f (column _ [x,y]) = 1 :=
      MonoidHom.mem_ker.mp (m (word_of (.refl _))).1
    rw [show f = _ from rfl,edge_on] at z
    exact absurd z (by decide)
  have b : (⊥ : Subgroup _) < S := by
    apply lt_of_le_not_ge bot_le
    intro m
    have z : column [x,y] [y,x] = 1 :=
      mem_bot.mp (m ⟨MonoidHom.mem_ker.mpr (edge_off _ _ h),word_of (.swap _ _ _)⟩)
    have g := edge_on y [x] ((List.Perm.swap x y []).nodup_iff.mpr h)
    have m : column [y,x] [y,x] = 1 := funext fun d =>
      congrFun z ⟨d.val,valid_perm d.property (.swap _ _ _)⟩
    rw [m,map_one] at g
    exact absurd g (by decide)
  haveI := finite_sub a.le
  have k := proper_double b
  simp only [card_bot,one_mul] at k
  exact (Nat.mul_le_mul_right 2 k).trans (proper_double a)

lemma recur_b (n : ℕ) (hn : 3 ≤ n) :
    b (n+2) = b n + b (n+1) + b (n+1) + 1 + (if n%2=1 then 1 else 0) := by
  have g := pell_ge n (by omega)
  have k := pell_ge (n+1) (by omega)
  have m := pell_mod n
  have p := pell_mod (n+1)
  simp only [b,pell_step]
  split_ifs <;> omega

theorem span_lower (l : List I) (nd : l.Nodup) :
    2^b (l.length+1) ≤ Nat.card (span l) := by
  induction l using WellFounded.induction (InvImage.wf List.length Nat.lt_wfRel.wf) with
  | h l ih =>
    match l with
    | [] => exact Nat.card_pos
    | [x] => exact one_actor x
    | [x,y] => rw [show 2^b ([x,y].length+1) = 4 by simp;decide];exact two_actors x y nd
    | x::y::a::l =>
      let s := a::l
      have h : Fresh x y s := by
        simp only [List.nodup_cons,List.mem_cons,not_or] at nd
        exact ⟨nd.1.1,by simp [s,nd.1.2.1,nd.1.2.2],by simp [s,nd.2.1.1,nd.2.1.2],
          List.nodup_cons.mpr nd.2.2⟩
      have U := ih s (by change s.length < _;simp [s]) h.nd
      have V := ih (x::s) (by change (x::s).length < _;simp [s]) (List.nodup_cons.mpr ⟨h.left,h.nd⟩)
      have c := Nat.mul_le_mul (Nat.mul_le_mul U V) V
      change 2^b (s.length+1+2) ≤ Nat.card (span (x::y::s))
      rw [show (x::s).length = s.length+1 by rfl] at c
      by_cases tiny : s.length=1
      · rw [tiny,show b (1+1+2) = 1+2+2 by decide,pow_add,pow_add]
        rw [tiny,show b (1+1)=1 by decide,show b (1+1+1)=2 by decide] at c
        exact c.trans (h.base_bound (by simp [s]))
      have big : 2 ≤ s.length := by have : 1 ≤ s.length := by simp [s]
                                    omega
      rw [recur_b _ (by omega),pow_add,pow_add,pow_add,pow_add,pow_one]
      split
      · rw [pow_one]
        exact (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 2 c)).trans (h.two_more big (by omega))
      · rw [pow_zero,mul_one]
        exact (Nat.mul_le_mul_right 2 c).trans (h.one_more big)

theorem visible_lower (n : ℕ) : 2^b (n+1) ≤ Nat.card (visible n) := by
  rw [visible_card]
  simpa only [Cubic.len] using span_lower _ (List.nodup_cons.mp (Cubic.nod n)).2

theorem multilinear_lower (n : ℕ) (hn : 1 ≤ n) : 2^b (n+1) ≤ full (n+1) n := by
  rw [size hn]
  exact (visible_lower n).trans (Nat.le_mul_of_pos_right _ Nat.card_pos)

end
end Br4.Plane

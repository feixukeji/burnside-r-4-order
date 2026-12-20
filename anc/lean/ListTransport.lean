import ListSource
import Rooted

/-! Every row produced by the enlargement of the six-letter relations
vanishes in the actual seventh layer. Splitting an actor requires a
weighted substitution and Jacobi. Appending only requires bracketing. -/
namespace Br4.Lists
open Burnside Subgroup
attribute [local irreducible] proposals6
set_option maxHeartbeats 800000

def changeRoot (a : Free7) (Y : Letter → Free7) :=
  lift (law 7) (fun j : Letter => if j=5 then a else Y j)

def shifted (j : Letter) (i : Letter) := y (rename j i)
def splitActor (j i : Letter) := if i=0 then bracket (y 0) (y j) else shifted j i

lemma base5 (w : W) : combAt 5 w = comb (x (d:=6)) (x 5) w := by
  have e : label 5 = id := by funext j; exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  unfold combAt
  rw [e];rfl

lemma apply5 (a : Free7) (Y : Letter → Free7) {w : W} (h : w.Perm five) :
    changeRoot a Y (combAt 5 w) = comb Y a w := by
  rw [base5,map_comb _ _ Y]
  · rw [changeRoot,lift_x,if_pos rfl]
  · intro j hj
    have ne : j ≠ 5 := by
      intro ej
      subst j
      exact (by decide : (5:Letter) ∉ five) (h.mem_iff.mp hj)
    rw [changeRoot,lift_x,if_neg ne]

lemma shifted_word (j : Letter) (w : W) (u : Free7) :
    comb (shifted j) u w = comb y u (w.map (rename j)) := by
  simp only [comb,List.foldl_map,shifted]

lemma shifted_part (j : Letter) (w : W) (u : Free7) (h : (0:Letter) ∉ w) :
    comb (splitActor j) u w = comb y u (w.map (rename j)) := by
  rw [←shifted_word]
  unfold comb
  have e : w.map (splitActor j) = w.map (shifted j) := by
    apply List.map_congr_left
    intro i hi
    exact if_neg (show i ≠ 0 from fun e => h (e ▸ hi))
  exact (List.foldl_map (f:=splitActor j) (g:=bracket) (init:=u) (l:=w)).symm.trans
    (by rw [e,List.foldl_map])

lemma split_one (j : Letter) {w : W} (h : w.Perm five) :
    q 7 (comb (splitActor j) root w) = q 7 (wordSum 6 (splitWords j w)) := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (h.mem_iff.mpr (by decide : (0:Letter) ∈ five))
  have len : a.length+b.length=4 := by
    have ht := h.length_eq
    rw [List.length_append,List.length_cons,show five.length = 5 by rfl] at ht
    omega
  have nod := h.nodup_iff.mpr (show five.Nodup by decide)
  have left : (0:Letter) ∉ a :=
    fun ha => (List.nodup_append.mp nod).2.2 0 ha 0 List.mem_cons_self rfl
  have right : (0:Letter) ∉ b :=
    (List.nodup_cons.mp (List.nodup_append.mp nod).2.1).1
  have ok (i : Letter) (hi : i ∈ a) : (i != 0) = true :=
    bne_iff_ne.mpr (fun e => left (e ▸ hi))
  have sw : splitWords j (a ++ 0::b) =
      [a.map (rename j) ++ 0::j::b.map (rename j),
       a.map (rename j) ++ j::0::b.map (rename j)] := by
    simp [splitWords,List.takeWhile_append_of_pos ok,List.dropWhile_append_of_pos ok]
  let u := comb y root (a.map (rename j))
  have hu : u ∈ L Free7 a.length := by
    simpa [u] using comb_mem y (a.map (rename j)) (all_zero root)
  have jac := jacobi_tail (law 7) hu (all_zero (y 0)) (all_zero (y j)) y (b.map (rename j))
  rw [show a.length+0+0+3+(b.map (rename j)).length=7 by simp; omega] at jac
  rw [comb_append,shifted_part j a _ left,sw]
  change q 7 (comb (splitActor j) (bracket u (splitActor j 0)) b) = _
  rw [shifted_part j b _ right,show splitActor j 0=bracket (y 0) (y j) from rfl]
  simp only [wordSum,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,map_mul,
    combAt,comb_append]
  exact jac

lemma extend_one (m : Mode) (j : Letter) {w : W} (h : w.Perm five) :
    q 7 (wordSum 6 (transform m j w)) =
      q 7 (match m with
        | .first => changeRoot (bracket root (y j)) (shifted j) (combAt 5 w)
        | .last => bracket (changeRoot root (shifted j) (combAt 5 w)) (y j)
        | .split => changeRoot root (splitActor j) (combAt 5 w)) := by
  cases m with
  | first =>
    simp only [transform,wordSum,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      apply5 _ _ h,shifted_word]
    rfl
  | last =>
    simp only [transform,wordSum,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      apply5 _ _ h,shifted_word]
    rw [combAt,comb_append]
    rfl
  | split =>
    simp only [transform,apply5 _ _ h]
    exact (split_one j h).symm

def operation (m : Mode) (j : Letter) (u : B 6) :=
  match m with
  | .first => changeRoot (bracket root (y j)) (shifted j) u
  | .last => bracket (changeRoot root (shifted j) u) (y j)
  | .split => changeRoot root (splitActor j) u

lemma operate_mul (m : Mode) (j : Letter) (u v : B 6) (hu : u ∈ L (B 6) 5)
    (hv : v ∈ L (B 6) 5) :
    q 7 (operation m j (u*v)) = q 7 (operation m j u) * q 7 (operation m j v) := by
  cases m with
  | first | split => simp only [operation,map_mul]
  | last =>
    let f := changeRoot root (shifted j)
    have e := q_comm (k:=7) (map_L f hv) (next_mem (map_L f hu) (y j)) (by decide)
    simp only [operation,map_mul,br_mul,map_inv]
    rw [e.inv_mul_cancel]

lemma transform_sum (m : Mode) (j : Letter) {r : SumW} (h : ∀ w ∈ r, w.Perm five) :
    q 7 (wordSum 6 (r.flatMap (transform m j))) = q 7 (operation m j (wordSum 5 r)) := by
  induction r with
  | nil => cases m <;> simp [wordSum,operation,bracket]
  | cons w r ih =>
    have hw := h w List.mem_cons_self
    have hr (v) (hv : v ∈ r) := h v (List.mem_cons_of_mem _ hv)
    have e : wordSum 6 ((w::r).flatMap (transform m j)) =
        wordSum 6 (transform m j w) * wordSum 6 (r.flatMap (transform m j)) := by
      simp only [wordSum,List.flatMap_cons,List.map_append,List.prod_append]
    rw [e,map_mul,ih hr,show wordSum 5 (w::r) = combAt 5 w * wordSum 5 r from rfl,
      operate_mul m j _ _ (combAt_mem 5 _ (five_covers.reorder hw).1)
        (sum_mem (fun v hv => five_covers.reorder (hr v hv))).1, extend_one m j hw]
    rfl

lemma operate_deep (m : Mode) (j : Letter) {u : B 6} (h : u ∈ joint 6) (hu : u ∈ L (B 6) 6) :
    operation m j u ∈ L Free7 7 := by
  cases m with
  | last => exact next_mem (map_L _ hu) _
  | first =>
    let f := changeRoot (bracket root (y j)) (shifted j)
    let d := fun i : ℕ => if i=5 then 1 else 0
    have a : hasWeights d f := by
      intro i
      by_cases e : i=5
      · subst i
        rw [show f (x 5) = bracket root (y j) by simp [f,changeRoot]]
        exact br_base _ _
      · change f (x i) ∈ L _ (if i.val=5 then 1 else 0)
        rw [if_neg (by omega : i.val ≠ 5)]
        exact mem_top _
    have v := weighted a h hu
    rw [show (∑ i ∈ Finset.range 6, d i) = 1 by simp [d]] at v
    exact v
  | split =>
    let f := changeRoot root (splitActor j)
    let d := fun i : ℕ => if i=0 then 1 else 0
    have a : hasWeights d f := by
      intro i
      by_cases e : i=0
      · subst i
        rw [show f (x 0) = bracket (y 0) (y j) by simp [f,changeRoot,splitActor]]
        exact br_base _ _
      · change f (x i) ∈ L _ (if i.val=0 then 1 else 0)
        rw [if_neg (by omega : i.val ≠ 0)]
        exact mem_top _
    have v := weighted a h hu
    rw [show (∑ i ∈ Finset.range 6, d i) = 1 by simp [d]] at v
    exact v

theorem transported (r : SumW) (hr : r ∈ combinations proposals6) :
    q 7 (wordSum 6 r) = 1 := by
  obtain ⟨⟨m,j⟩,_,hh⟩ := List.mem_flatMap.mp hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hh
  obtain ⟨perm,mem,deep⟩ := source hs
  rw [transform_sum _ _ perm,q_kill]
  exact operate_deep _ _ deep mem

end Br4.Lists

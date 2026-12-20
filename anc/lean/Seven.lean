import Reduction

/-! The arithmetic and group-theoretic join for the separate rank-seven
argument. The inequalities are explicit hypotheses, not imported axioms. -/
namespace Br4.Seven
open Burnside Subgroup Finset
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 130000

abbrev B7 := Burnside.B 7
noncomputable abbrev factor (i : ℕ) := (L B7 (i+1)).relIndex (L B7 i)

def raw (i : ℕ) :=
  [14,21,112,518,1806,4004,7561,11892,16640,19711,19293,16491,
   12083,7133,3591,1561,476,112,28,0][i]?.getD 0

def corrected (i : ℕ) := if i=7 then 11891 else raw i
def proper (i : ℕ) := binom (fun s => if s=7 then 0 else row s (i+1)) 7
def extra8 := 7*84+6+6
def extra13 := 7*84+105*35+210*14+35*6+21*6+1

/-- Intervals are entered as [a-1,b] in mathlib's zero-based series.
The first four weights follow from the small ranks. The affine result in
weight thirteen is replaced and is not added to the other evidence. -/
def affine : List (ℕ × ℕ × ℕ) :=
  [(4,7,13371),(7,8,11891),(8,10,36351),(10,11,19293),(11,12,16491),
   (13,14,7133),(14,15,3591),(15,16,1561),(16,17,476),(17,18,112),(18,19,28)]

structure Bounds : Prop where
  upper : ∀ i < 20, factor i ≤ 2^raw i
  lower : ∀ a b e, (a,b,e) ∈ affine → 2^e ≤ (L B7 b).relIndex (L B7 a)
  eight : full 7 7 ≤ 2^extra8
  thirteen : 2^extra13 ≤ full 7 12

lemma split (i : ℕ) : factor i = full 7 i * 2^proper i := by
  rw [factor,layer_card]
  exact proper_part (fun s => row s (i+1)) i 7 (fun s hs => small_full s _ (by omega))

lemma upper' (h : Bounds) (i : ℕ) (hi : i < 20) : factor i ≤ 2^corrected i := by
  by_cases eq : i=7
  · subst i
    have e : corrected 7 = extra8 + proper 7 := by decide
    rw [split,e,pow_add]
    exact Nat.mul_le_mul_right _ h.eight
  · rw [corrected,if_neg eq]
    exact h.upper i hi

lemma thirteen (h : Bounds) : 2^12083 ≤ factor 12 := by
  rw [split,show 12083 = extra13 + proper 12 by decide,pow_add]
  exact Nat.mul_le_mul_right _ h.thirteen

lemma extend {a b e p : ℕ} (ab : a ≤ b)
    (g : 2^e ≤ (L B7 b).relIndex (L B7 a))
    (h : 2^p ≤ (L B7 a).index) : 2^(e+p) ≤ (L B7 b).index := by
  rw [←relIndex_mul_index (lowerCentralSeries_antitone ab),pow_add]
  exact Nat.mul_le_mul g h

lemma lower' (h : Bounds) : 2^123046 ≤ (L B7 19).index := by
  have s := index_sum 7 (fun i => predicted 7 (i+1)) 4 (fun i hi => through_six 7 i (by omega))
  have a : 2^665 ≤ (L B7 4).index := by
    rw [s,show (∑ i ∈ range 4, predicted 7 (i+1))=665 by decide]
  have b := extend (by decide) (h.lower 4 7 13371 (by decide)) a
  have c := extend (by decide) (h.lower 7 8 11891 (by decide)) b
  have d := extend (by decide) (h.lower 8 10 36351 (by decide)) c
  have e := extend (by decide) (h.lower 10 11 19293 (by decide)) d
  have f := extend (by decide) (h.lower 11 12 16491 (by decide)) e
  have g := extend (Nat.le_succ 12) (thirteen h) f
  have i := extend (by decide) (h.lower 13 14 7133 (by decide)) g
  have j := extend (by decide) (h.lower 14 15 3591 (by decide)) i
  have k := extend (by decide) (h.lower 15 16 1561 (by decide)) j
  have l := extend (by decide) (h.lower 16 17 476 (by decide)) k
  have m := extend (by decide) (h.lower 17 18 112 (by decide)) l
  have z := extend (Nat.le_succ 18) (h.lower 18 19 28 (by decide)) m
  exact z

def cost (n : ℕ) := ∑ i ∈ range n, corrected i

lemma total (h : Bounds) (n : ℕ) (hn : n ≤ 19) :
    (L B7 n).index = 2^cost n := by
  have up (j : ℕ) (hj : j ≤ 19) : (L B7 j).index ≤ 2^cost j := by
    induction j with
    | zero => simp [show L B7 0 = ⊤ from rfl,cost]
    | succ j ih =>
      rw [←relIndex_mul_index (lowerCentralSeries_antitone (Nat.le_succ j)),cost,
          sum_range_succ,add_comm,pow_add]
      exact Nat.mul_le_mul (upper' h j (by omega)) (ih (by omega))
  induction hn using Nat.decreasingInduction with
  | self =>
    apply le_antisymm (up _ le_rfl)
    rw [show cost 19 = 123046 by decide]
    exact lower' h
  | of_succ n hn ih =>
    apply le_antisymm (up n hn.le)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=corrected n) (by decide : 0 < 2))
    rw [←relIndex_mul_index (lowerCentralSeries_antitone (Nat.le_succ n)),
        cost,sum_range_succ,add_comm,pow_add] at ih
    rw [cost,←ih]
    exact Nat.mul_le_mul_right _ (upper' h n (by omega))

theorem factors (h : Bounds) (i : ℕ) (hi : i < 19) : factor i = 2^corrected i := by
  have eq := total h (i+1) hi
  rw [←relIndex_mul_index (lowerCentralSeries_antitone (Nat.le_succ i)),
    total h i (by omega),cost,cost,sum_range_succ,add_comm,pow_add] at eq
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) eq

theorem seven (h : Bounds) :
    Nat.card B7 = 2^123046 ∧ Group.nilpotencyClass B7 = 19 := by
  have z : factor 19 ≤ 1 := by simpa [corrected,raw] using upper' h 19 (by decide)
  have pos : 0 < factor 19 := by rw [factor,layer_card];exact Nat.card_pos
  have ze : factor 19 = 1 := Nat.le_antisymm z pos
  rw [factor,relIndex_eq_one] at ze
  have stop := stabilize 19 (le_antisymm ze (lowerCentralSeries_antitone (by decide)))
  constructor
  · have exactAll := total h 19 le_rfl
    rwa [stop,index_bot,show cost 19 = 123046 by decide] at exactAll
  · apply le_antisymm (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp stop)
    by_contra! lt
    have vanish : L B7 18 = ⊥ := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega)
    have f := factors h 18 (by decide)
    rw [factor,vanish,relIndex_eq_one.mpr bot_le] at f
    exact absurd f (by decide)

end Br4.Seven

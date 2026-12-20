import FaceConverse
import FaceSeven

/-! Reduction to one relation in each odd arity from nine on. -/
namespace Br4.Face
open Burnside Polar Finset
noncomputable section
variable {r s i : ℕ}
set_option maxHeartbeats 1600000

/-- At fixed rank r, splitting every triple adds at most r-1 positions. -/
def SeedsUpTo (r : ℕ) := ∀ q, 9 ≤ q → q < 2*r → q%2=1 → Seed q

theorem of_seeds (z : SeedsUpTo r) : FaceEquations r := by
  intro s hs hr i _ _ _ hi M T sub o _ ne
  apply collapse hi sub hs o ne
  have m := size_le M
  by_cases e : s+(s-M.card)=7
  · rw [e];exact seven
  exact z _ (by omega) (by omega) (by omega)

theorem of_equations (hr : 9 ≤ r) (odd : r%2=1) (z : FaceEquations r) : Seed r := by
  let U : SetOf r := if r%4=1 then {⟨0,by omega⟩} else ∅
  have c : U.card=(if r%4=1 then 1 else 0) := by unfold U;split <;> simp
  have k : U.card ≤ 1 := by split at c <;> omega
  exact of_rule hr odd U c (by omega) (z r (by omega) le_rfl _ (by omega) (by omega) (by omega) _)

theorem equivalence :
    (∀ r, FaceEquations r) ↔ (∀ q, 9 ≤ q → q%2=1 → Seed q) :=
  ⟨fun a q h o => of_equations h o (a q),fun a r => of_seeds (r:=r) (fun q h _ => a q h)⟩

theorem early_rule (hs : 7 ≤ s) (h : 4 ≤ i) (short : i < 10 ∨ (s=7 ∧ i<11)) :
    faceRule s h := by
  intro M T sub o w ne
  apply collapse h sub hs o ne
  have m := size_le M
  rw [show s+(s-M.card)=7 by unfold exception at ne;omega]
  exact seven

end
end Br4.Face

namespace Br4
open Burnside Polar Finset

theorem full_through_ten (s i : ℕ) (h : i < 10 ∨ (s=7 ∧ i<11)) :
    full s i=2^row s (i+1) := by
  by_cases sm : s ≤ 6
  · exact small_full _ _ sm
  by_cases low : i<8
  · exact full_through_eight _ _ (.inr low)
  rcases lt_trichotomy s (i+1) with lt|eq|gt
  · have hi : 4 ≤ i := by omega
    exact row_from_points (by omega) lt (by omega) hi (Face.early_rule (by omega) hi h)
      (NextMark.all_signals (by omega) lt hi)
  · subst s;exact diagonal_exact i
  rw [row_short s _ gt,pow_zero];exact full_too_short _ _ gt

theorem through_ten (r i : ℕ) (hi : i<10 ∨ (r≤7 ∧ i<11)) :
    (L (B r) (i+1)).relIndex (L (B r) i) = 2^predicted r (i+1) := by
  rw [layer_card]
  apply reconstruct_layer i r (fun s => row s (i+1))
  intro s hs
  by_cases k : s ≤ 6
  · exact small_full _ _ k
  exact full_through_ten s i (by omega)

theorem first_ten_index (r : ℕ) :
    (L (B r) 10).index = 2 ^ (∑ i ∈ range 10, predicted r (i+1)) :=
  index_sum r (fun i => predicted r (i+1)) 10 (fun i h => through_ten r i (.inl h))

set_option exponentiation.threshold 400000 in
set_option maxHeartbeats 2000000 in
theorem new_factors :
    (L (B 7) 9).relIndex (L (B 7) 8) = 2^16640 ∧
    (L (B 7) 10).relIndex (L (B 7) 9) = 2^19711 ∧
    (L (B 7) 11).relIndex (L (B 7) 10) = 2^19293 ∧
    (L (B 8) 9).relIndex (L (B 8) 8) = 2^67055 ∧
    (L (B 8) 10).relIndex (L (B 8) 9) = 2^96272 ∧
    (L (B 9) 9).relIndex (L (B 9) 8) = 2^222381 ∧
    (L (B 9) 10).relIndex (L (B 9) 9) = 2^374993 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    refine (through_ten _ _ (by decide)).trans ?_
    exact congrArg (fun n : ℕ => (2:ℕ)^n) (by decide)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
set_option exponentiation.threshold 1000000 in
theorem quotient_values :
    Nat.card (B 7 ⧸ L (B 7) 11) = 2^81571 ∧
    Nat.card (B 8 ⧸ L (B 8) 10) = 2^238551 ∧
    Nat.card (B 9 ⧸ L (B 9) 10) = 2^791084 := by
  have h := index_sum 7 (fun i => predicted 7 (i+1)) 11
    (fun i hi => through_ten 7 i (.inr ⟨le_rfl,hi⟩))
  rw [←Subgroup.index_eq_card,←Subgroup.index_eq_card,←Subgroup.index_eq_card,h,
    first_ten_index,first_ten_index]
  constructor
  · exact congrArg (fun n : ℕ => (2:ℕ)^n) (by decide)
  constructor <;> exact congrArg (fun n : ℕ => (2:ℕ)^n) (by decide)

set_option exponentiation.threshold 7000000 in
theorem numerical_of_seeds (z : Face.SeedsUpTo 9) :
    Nat.card (B 7) = 2^123046 ∧ Nat.card (B 8) = 2^837223 ∧ Nat.card (B 9) = 2^5709579 := by
  have h (r : ℕ) (le : r ≤ 9) : FaceEquations r :=
    Face.of_seeds (fun q lo hi => z q lo (by omega))
  exact ⟨(h 7 (by decide)).order.1,(h 8 (by decide)).order.1,(h 9 le_rfl).order.1⟩

end Br4

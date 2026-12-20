import SeedMixed

/-! The first repeated layer at every support, and the remaining
hypothesis on the 1 mod 4 supports only. -/
namespace Br4
open Burnside Polar Finset
set_option maxHeartbeats 1500000

theorem full_first_repeated (s : ℕ) : full s s = 2^row s (s+1) := by
  by_cases k : s≤6
  · exact small_full s s k
  by_cases e : s%4=3
  · have h : 4≤s := by omega
    apply row_from_points (by omega) (by omega) (by omega) h _
      (NextMark.all_signals (by omega) (by omega) h)
    intro M B sub o n a
    have m := Face.size_le M
    apply Face.collapse h sub (by omega) o a
    rw [show s+(s-M.card)=s by omega]
    exact Face.seed_three (by omega) e
  exact first_repeated (by omega) e

theorem full_second_repeated (s : ℕ) (o : s%4 ≠ 1) :
    full s (s+1) = 2^row s (s+2) := by
  by_cases k : s≤6
  · exact small_full s (s+1) k
  have h : 4≤s+1 := by omega
  apply row_from_points (by omega) (by omega) (by omega) h _
    (NextMark.all_signals (by omega) (by omega) h)
  intro M B sub odd n a
  have m := Face.size_le M
  apply Face.collapse h sub (by omega) odd a
  rw [show s+(s-M.card)=s by omega]
  exact Face.seed_three (by omega) (by omega)

namespace Cyclic

/-- The order, factors and class now require only the isolated arities 1 mod 4. -/
theorem finish {r : ℕ} (p : UpTo r) :
    (Nat.card (B r)=2^exponent r ∧ (exponent r : ℝ)=closed r) ∧
    (∀ i, (L (B r) (i+1)).relIndex (L (B r) i)=2^predicted r (i+1)) ∧
    (7≤r → Group.nilpotencyClass (B r)=3*r-2) :=
  ⟨(reduce p).order,(reduce p).factors,(reduce p).nilpotency⟩

theorem from_readings
    (m : ∀ r [NeZero r], 9≤r → r%4=1 → ∀ h : 4≤r+1, ThreeReadings r h) :
    ∀ r, FaceEquations r := by
  apply Face.remaining_iff.mpr
  intro r hr o
  letI : NeZero r := ⟨by omega⟩
  exact seed_of_readings hr o (m r hr o (by omega))

end Cyclic
end Br4

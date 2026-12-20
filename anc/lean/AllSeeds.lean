import SeedScalar

/-! Unconditional order and lower central factors of B(r,4). The lower
central series in Burnside.L starts at index zero. -/
namespace Br4
open Burnside

theorem Cyclic.scalar_rule (r : ℕ) [NeZero r] (_hr : 9 ≤ r) (o : r%4=1) :
    Cyclic.ScalarRule r := by
  intro i b w nd len
  have g := (List.nodup_cons.mp nd).2
  simp only [List.length_cons] at len
  exact Cyclic.Scan.vanish g (by omega)

theorem Face.all_seeds : ∀ q, 9 ≤ q → q%2=1 → Face.Seed q :=
  Cyclic.universal Cyclic.scalar_rule

theorem Polar.all_faces : ∀ r, Polar.FaceEquations r :=
  Face.equivalence.mpr Face.all_seeds

theorem all_order (r : ℕ) :
    Nat.card (B r)=2^exponent r ∧ (exponent r : ℝ)=closed r :=
  (Polar.all_faces r).order

theorem all_factors (r i : ℕ) :
    (L (B r) (i+1)).relIndex (L (B r) i) = 2^predicted r (i+1) :=
  (Polar.all_faces r).factors i

theorem all_nilpotency (r : ℕ) (hr : 7 ≤ r) :
    Group.nilpotencyClass (B r)=3*r-2 :=
  (Polar.all_faces r).nilpotency hr

set_option exponentiation.threshold 7000000 in
theorem orders_789 :
    Nat.card (B 7) = 2^123046 ∧ Nat.card (B 8) = 2^837223 ∧ Nat.card (B 9) = 2^5709579 :=
  ⟨(all_order 7).1,(all_order 8).1,(all_order 9).1⟩

theorem classes_789 :
    Group.nilpotencyClass (B 7)=19 ∧ Group.nilpotencyClass (B 8)=22 ∧
    Group.nilpotencyClass (B 9)=25 :=
  ⟨all_nilpotency 7 le_rfl,all_nilpotency 8 (by decide),all_nilpotency 9 (by decide)⟩

end Br4

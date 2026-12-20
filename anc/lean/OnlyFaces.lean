import AllLower

/-! The order theorem, individual factors and nilpotency class from the remaining explicit face equations. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

/-- One product identity per allowed doubled set. `Br4.Polar.all_faces`
    in AllSeeds proves these identities in every rank. -/
def FaceEquations (r : ℕ) :=
  ∀ s, 7≤s → s≤r → ∀ i, 8≤ i → s < i+1 → i+1<3*s → ∀ h : 4≤ i, faceRule s h

variable {r : ℕ}
theorem FaceEquations.points (h : FaceEquations r) : Points r :=
  ⟨h,fun _ hs _ _ _ lo _ hi => NextMark.all_signals (by omega) lo hi⟩

theorem FaceEquations.order (h : FaceEquations r) :
    Nat.card (B r)=2^exponent r ∧ (exponent r : ℝ)=closed r := h.points.order

theorem FaceEquations.factors (h : FaceEquations r) (i : ℕ) :
    (L (B r) (i+1)).relIndex (L (B r) i)=2^predicted r (i+1) :=
  general_factors h.points.bounds.remaining i

theorem FaceEquations.nilpotency (h : FaceEquations r) (hr : 7≤r) :
    Group.nilpotencyClass (B r) = 3*r-2 := by
  have lo := (class_interval r (by omega)).1
  have eq := h.factors (3*r-2)
  have z : predicted r (3*r-2+1)=0 := by
    rw [predicted,binom]
    apply sum_eq_zero
    intro s b
    have k := mem_range.mp b
    rw [show row s (3*r-2+1)=0 from
      (if t : 7≤s then top_zero _ _ t (by omega) else row_high _ _ (by omega)),Nat.mul_zero]
  rw [z,pow_zero,Subgroup.relIndex_eq_one] at eq
  have step := le_antisymm (show L (B r) (3*r-2+1) ≤ L (B r) (3*r-2) from
    lowerCentralSeries_antitone (Nat.le_succ _)) eq
  have stop := Burnside.stabilize (G:=B r) (3*r-2) step.symm
  exact le_antisymm (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp stop) lo

end
end Br4.Polar

import ShapeSums
import PellFloor

/-! Section 8. An exact formula for the actual layers using the path
tests. This keeps the joint kernel, even in weights where different
triple sets and numbers of doubled labels coexist. -/
namespace Br4.Polar
open Burnside Subgroup Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

def paths (hi : 4 ≤ i) := Plane.readings.comp (Cubic.equivalence i (by omega)).symm.toMonoidHom
def inspect (hi : 4 ≤ i) (p : Profile s i) := test hi (paths hi) p
def viewSize (hi : 4 ≤ i) (p : Profile s i) := Nat.card ((profile p).map (inspect hi p))
def collective (s : ℕ) (hi : 4 ≤ i) : Subgroup (Space s i) :=
  ⨆ p : Profile s i, profile p ⊓ (inspect hi p).ker

lemma bad_size (hi : 4 ≤ i) {p : Profile s i} (n : ¬admissible p) : viewSize hi p = 1 := by
  rw [viewSize,bad_zero p n,Subgroup.map_bot,card_bot]

theorem path_formula (hs : 5 ≤ s) (hi : 4 ≤ i) :
    full s i = 2^Engel.count s i *
      ((∏ p ∈ bounded s i, viewSize hi p) * Nat.card (collective s hi)) := by
  have eq : (∏ p ∈ bounded s i, viewSize hi p) = ∏ p : Profile s i, viewSize hi p :=
    prod_filter_of_ne (fun _ _ ne => by_contra fun h => ne (bad_size hi h))
  rw [eq]
  exact profile_formula hs hi (paths hi)

theorem path_lower (hs : 5 ≤ s) (hi : 4 ≤ i) (f : Contribution)
    (low : ∀ p : Profile s i, admissible p → 2^atProfile f p ≤ viewSize hi p) :
    2^(Engel.count s i + aggregate s (i+1) (timesChoices f)) ≤ full s i := by
  have h : (∏ p ∈ bounded s i, 2^atProfile f p) ≤ ∏ p ∈ bounded s i, viewSize hi p :=
    prod_le_prod' (fun p hp => low p ((in_bounded p).mp hp))
  rw [prod_pow_eq_pow_sum,grouped] at h
  rw [pow_add,path_formula hs hi]
  exact Nat.mul_le_mul_left _ (h.trans (Nat.le_mul_of_pos_right _ Nat.card_pos))

theorem path_exact (hs : 5 ≤ s) (hi : 4 ≤ i)
    (img : ∀ p : Profile s i, admissible p → viewSize hi p = 2^atProfile detected p)
    (ker : Nat.card (collective s hi) = 2^aggregate s (i+1) hidden) :
    full s i = 2^row s (i+1) := by
  rw [path_formula hs hi,ker,row_split (by omega),pow_add,pow_add,
    ←prod_pow_eq_pow_sum]
  exact congrArg (fun k : ℕ => 2^Engel.count s i * (k * 2^aggregate s (i+1) hidden))
    (prod_congr rfl (fun p hp => img p ((in_bounded p).mp hp)))

/-- These statements are mathematical targets, not additional axioms. -/
structure PathRanks (r : ℕ) : Prop where
  detectedSize : ∀ s, 7 ≤ s → s ≤ r → ∀ i, ∀ _hi : 8 ≤ i, s ≤ i+1 → i+1 ≤ 3*s-1 →
    ∀ p : Profile s i, admissible p → viewSize (by omega) p = 2^atProfile detected p
  jointKernel : ∀ s, 7 ≤ s → s ≤ r → ∀ i, ∀ _hi : 8 ≤ i, s ≤ i+1 → i+1 ≤ 3*s-1 →
    Nat.card (collective s (i:=i) (by omega)) = 2^aggregate s (i+1) hidden

theorem layers_of_paths {r : ℕ} (h : PathRanks r) : LargeSupport r := by
  intro s hs hr i lo hi
  by_cases g : i < 8
  · exact full_through_eight _ _ (.inr g)
  exact path_exact (by omega) (by omega) (h.detectedSize s hs hr i (by omega) lo hi)
    (h.jointKernel s hs hr i (by omega) lo hi)

theorem order_of_paths {r : ℕ} (h : PathRanks r) :
    Nat.card (B r) = 2^exponent r ∧ (exponent r : ℝ) = closed r :=
  order_from_large r (layers_of_paths h)

end
end Br4.Polar

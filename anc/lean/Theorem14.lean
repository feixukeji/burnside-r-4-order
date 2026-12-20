import WitnessBounds

/-! Exact order contribution of the homogeneous Engel ideal, and the
reduction to the group layer modulo that ideal. -/
namespace Br4.Engel
open Burnside Subgroup Finset

theorem exact_count (s i : ℕ) (hs : 5 ≤ s) :
    Nat.card (portion s i) = 2^count s i := by
  refine le_antisymm (upper _ _ hs) ?_
  by_cases a : i=s
  · subst i;simpa [count] using Witness.edges s (by omega)
  by_cases b : i=s+1
  · subst i;simpa [count] using Witness.vertices s (by omega)
  rw [count,if_neg a,if_neg b,add_zero,pow_zero]
  exact Nat.card_pos

abbrev whole (s i : ℕ) := (killed s i s).map (layer s i).subtype

theorem size_whole (s i : ℕ) : Nat.card (whole s i) = full s i := by
  let g := (layer s i).subtype.comp (killed s i s).subtype
  have inj : Function.Injective g := fun _ _ h => Subtype.ext (Subtype.ext h)
  have eq : whole s i = g.range := by rw [MonoidHom.range_comp,subtype_range]
  rw [eq]
  exact (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm

/-- The order of the full-support component after quotienting by R. -/
noncomputable def reduced (s i : ℕ) := (portion s i).relIndex (whole s i)

theorem decomposition (s i : ℕ) (hs : 5 ≤ s) :
    full s i = 2^count s i * reduced s i := by
  rw [←size_whole,←exact_count _ _ hs,reduced,←relIndex_bot_left,←relIndex_bot_left,
      relIndex_mul_relIndex _ _ _ bot_le (show portion s i ≤ whole s i from inf_le_left)]

theorem contribution (s i : ℕ) (hs : 5 ≤ s) : 2^count s i ≤ full s i := by
  rw [←size_whole,←exact_count _ _ hs]
  exact Subgroup.card_le_of_le inf_le_left

/-- The remaining double sum of Theorem 2, now separated from the two
terms outside that sum. The argument n is the ordinary weight. -/
def quotientBits (s n : ℕ) :=
  ∑ m ∈ range (s+1), s.choose m *
    ∑ d ∈ range (m+1), if n = 3*(s-m)+m+d then piece m d (s-m) else 0

theorem row_eq (s i : ℕ) (hs : 5 ≤ s) : row s (i+1) = count s i + quotientBits s (i+1) := by
  rw [row,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  simp only [count,quotientBits,Nat.succ_inj,
    show i+1=s+2 ↔ i=s+1 by omega]

theorem reduce_upper (s i : ℕ) (hs : 5 ≤ s) :
    full s i ≤ 2^row s (i+1) ↔ reduced s i ≤ 2^quotientBits s (i+1) := by
  rw [decomposition _ _ hs,row_eq _ _ hs,pow_add,Nat.mul_le_mul_left_iff (by positivity)]

theorem reduce_lower (s i : ℕ) (hs : 5 ≤ s) :
    2^row s (i+1) ≤ full s i ↔ 2^quotientBits s (i+1) ≤ reduced s i := by
  rw [decomposition _ _ hs,row_eq _ _ hs,pow_add,Nat.mul_le_mul_left_iff (by positivity)]

theorem reduce_exact (s i : ℕ) (hs : 5 ≤ s) :
    full s i = 2^row s (i+1) ↔ reduced s i = 2^quotientBits s (i+1) := by
  rw [le_antisymm_iff,reduce_upper _ _ hs,reduce_lower _ _ hs,le_antisymm_iff]

end Br4.Engel

import Words
import SumRows
import Closed

/-! Precise boundary of the formal argument.

For each support >= 7 only weights s through 3s-1 are requested. The first
zero suffices by nilpotence. No claim about these remaining dimensions
is introduced as an axiom. Small ranks need no hypotheses. -/

namespace Br4
open Burnside Subgroup Finset

lemma row_short (s n : ℕ) (h : n < s) : row s n = 0 := by
  by_cases sm : s ≤ 3
  · interval_cases s <;> interval_cases n <;> rfl
  simp [row,show s ≠ 0 by omega,show s ≠ 1 by omega,show s ≠ 2 by omega,
    show s ≠ 3 by omega,show n ≠ s+1 by omega,show n ≠ s+2 by omega]
  intro i hi
  right
  intro j hj he
  omega

lemma top_zero (s n : ℕ) (hs : 7 ≤ s) (hn : 3*s-1 ≤ n) : row s n = 0 := by
  simp [row,show s ≠ 0 by omega,show s ≠ 1 by omega,show s ≠ 2 by omega,
    show s ≠ 3 by omega,show n ≠ s+1 by omega,show n ≠ s+2 by omega]
  intro m hm
  right
  intro d hd he
  have : m=0 ∨ (m=1 ∧ d=1) := by omega
  rcases this with rfl|⟨rfl,rfl⟩
  · have : d=0 := by omega
    subst d
    simp [piece,b,H,show s ≠ 0 by omega]
  · simp [piece,b,H,show s-1 ≠ 0 by omega]

def LargeSupport (r : ℕ) : Prop :=
  ∀ s, 7 ≤ s → s ≤ r → ∀ i, s ≤ i+1 → i+1 ≤ 3*s-1 → full s i = 2^row s (i+1)

/-- Equation (1) holds in weights 1 through 6 for *every* finite rank. -/
theorem through_six (r i : ℕ) (hi : i < 6) :
    (L (B r) (i+1)).relIndex (L (B r) i) = 2^predicted r (i+1) := by
  rw [layer_card]
  apply reconstruct_layer i r (fun s => row s (i+1))
  intro s _
  by_cases h : s ≤ 6
  · exact small_full s i h
  · have ht : i+1 < s := by omega
    rw [full_too_short s i ht,row_short s _ ht,pow_zero]

lemma short_or_assumed (r : ℕ) (h : LargeSupport r) (s i : ℕ) (hs : s ≤ r)
    (hi : i+1 ≤ 3*s-1) : full s i = 2^row s (i+1) := by
  by_cases sm : s ≤ 6
  · exact small_full s i sm
  by_cases under : i+1 < s
  · rw [full_too_short s i under,row_short s _ under,pow_zero]
  exact h s (by omega) hs i (by omega) hi

lemma vanish (r i : ℕ) (hi : L (B r) i = ⊥) : full r i = 1 := by
  have ht : layer r i = ⊥ := by unfold layer; rw [hi,Subgroup.map_bot]
  haveI : Subsingleton (layer r i) := by rw [ht]; infer_instance
  exact Nat.card_unique

lemma finish_high (r : ℕ) (h : LargeSupport r) :
    ∀ s ≤ r, ∀ i, full s i = 2^row s (i+1) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs i
    by_cases sm : s ≤ 6
    · exact small_full s i sm
    by_cases early : i+1 ≤ 3*s-1
    · exact short_or_assumed r h s i hs early
    let j := 3*s-2
    have e : j+1 = 3*s-1 := by unfold j; omega
    have all (t : ℕ) (ht : t ≤ s) : full t j = 2^(0 : ℕ) := by
      rcases Nat.lt_or_eq_of_le ht with lt|rfl
      · rw [ih t lt (by omega) j,row_high t _ (by omega)]
      · rw [short_or_assumed r h _ _ hs e.le,top_zero _ _ (by omega) e.ge]
    have zero : Nat.card (layer s j) = 1 := by
      rw [reconstruct_layer j s (fun _ => 0) all]
      simp [binom]
    rw [←layer_card,relIndex_eq_one] at zero
    have stop := stabilize j (le_antisymm zero (lowerCentralSeries_antitone (by omega)))
    have last : L (B s) i = ⊥ := by
      apply eq_bot_iff.mpr
      rw [←stop]
      exact lowerCentralSeries_antitone (by omega)
    rw [vanish _ _ last,top_zero s _ (by omega) (by omega),pow_zero]

/-- Conditional Theorem 2 for arbitrary rank. -/
theorem factors_from_large (r : ℕ) (h : LargeSupport r) (i : ℕ) :
    (L (B r) (i+1)).relIndex (L (B r) i) = 2^predicted r (i+1) := by
  rw [layer_card]
  exact reconstruct_layer i r (fun s => row s (i+1)) (fun s hs => finish_high r h s hs i)

lemma index_sum (r : ℕ) (f : ℕ → ℕ) (N : ℕ)
    (h : ∀ i < N, (L (B r) (i+1)).relIndex (L (B r) i) = 2^f i) :
    (L (B r) N).index = 2 ^ (∑ i ∈ range N, f i) := by
  induction N with
  | zero => rw [show L (B r) 0 = ⊤ from rfl,index_top,sum_range_zero,pow_zero]
  | succ n ih =>
    rw [←relIndex_mul_index (lowerCentralSeries_antitone (Nat.le_succ n)),
      h n (by omega),ih (fun i hi => h i (by omega)),sum_range_succ,pow_add,Nat.mul_comm]

theorem first_six_index (r : ℕ) :
    (L (B r) 6).index = 2 ^ (∑ i ∈ range 6, predicted r (i+1)) :=
  index_sum r (fun i => predicted r (i+1)) 6 (through_six r)

/-- The arithmetic and termination argument only needs the first 3r+1 layers. -/
theorem order_from_factors (r : ℕ)
    (h : ∀ i ≤ 3*r, (L (B r) (i+1)).relIndex (L (B r) i) = 2^predicted r (i+1)) :
    Nat.card (B r) = 2^exponent r := by
  have endLayer := h (3*r) le_rfl
  have z : predicted r (3*r+1) = 0 := by
    unfold predicted binom
    apply sum_eq_zero
    intro s hs
    rw [mem_range] at hs
    dsimp only
    rw [row_high _ _ (by omega),mul_zero]
  rw [z,pow_zero,relIndex_eq_one] at endLayer
  have last := stabilize (3*r) (le_antisymm endLayer (lowerCentralSeries_antitone (by omega)))
  have eq := index_sum r (fun i => predicted r (i+1)) (3*r) (fun i hi => h i hi.le)
  rw [last,index_bot,sum_predicted] at eq
  exact eq

/-- Conditional Theorem 1 with its real-valued closed form. -/
theorem order_from_large (r : ℕ) (h : LargeSupport r) :
    Nat.card (B r) = 2^exponent r ∧ (exponent r : ℝ) = closed r :=
  ⟨order_from_factors r (fun i _ => factors_from_large r h i), exponent_closed r⟩

/-- Unconditional Theorem 1 for ranks 0 to 6. -/
theorem order_le_six (r : ℕ) (hr : r ≤ 6) :
    Nat.card (B r) = 2^exponent r ∧ (exponent r : ℝ) = closed r :=
  order_from_large r (fun s h7 hs => by omega)

theorem numerical_orders :
    Nat.card (B 1) = 2^2 ∧ Nat.card (B 2) = 2^12 ∧ Nat.card (B 3) = 2^69 ∧
    Nat.card (B 4) = 2^422 ∧ Nat.card (B 5) = 2^2728 ∧ Nat.card (B 6) = 2^18191 := by
  refine ⟨?_,?_,?_,?_,?_,order_B64⟩
  all_goals rw [(order_le_six _ (by decide)).1]; congr 1

end Br4

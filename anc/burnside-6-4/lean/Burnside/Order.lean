import Burnside.Third

/-! The two certificate interfaces. Neither record is a hypothesis about the
order of the group. Constructing their inhabitants is a further proof obligation.
Indices in `L` start at zero, weights in the paper start at one. -/

namespace Burnside
open Subgroup Group

/-- Number of proposed names at weight k+3. -/
def width : ℕ → ℕ
  | 0 => 70
  | 1 => 280
  | 2 => 819
  | 3 => 1449
  | 4 => 2261
  | 5 => 2805
  | 6 => 3130
  | 7 => 2925
  | 8 => 2094
  | 9 => 1301
  | 10 => 694
  | 11 => 245
  | 12 => 70
  | 13 => 21
  | _ => 0

def budget : ℕ → ℕ
  | 0 => 97
  | k+1 => width (k+1) + budget k

theorem upper_addition : budget 13 = 18191 := by decide
theorem through_nine : budget 6 = 10841 := by decide

/-- A word certificate for the upper calculation. The last column uses
the empty alphabet. No independence or normal-form uniqueness is required. -/
structure ColumnCertificate where
  names : (k : ℕ) → Fin (width k) → B 6
  occurs : ∀ k ≤ 14, ∀ j, names k j ∈ L (B 6) (k+2)
  initial : ∀ p : Triple 6, ∃ w : List (Fin (width 0)),
    q 3 (triWord p) = q 3 (w.map (names 0)).prod
  rewrite : ∀ k < 14, ∀ j t, ∃ w : List (Fin (width (k+1))),
    q (k+4) (bracket (names k j) (x t)) = q (k+4) (w.map (names (k+1))).prod

theorem ColumnCertificate.span (c : ColumnCertificate) (k : ℕ) (hk : k ≤ 14) :
    Spans (k+2) (c.names k) := by
  induction k with
  | zero => exact (triple_spans 6).replace (c.occurs 0 (by decide)) c.initial
  | succ k ih =>
    have s := (ih (by omega)).step (law 6) (generated 6)
    exact s.replace (c.occurs _ hk) (fun p => c.rewrite k hk p.1 p.2)

theorem ColumnCertificate.terminates (c : ColumnCertificate) : L (B 6) 16 = ⊥ := by
  apply stabilize
  apply le_antisymm _ (lowerCentralSeries_antitone (by decide))
  apply (c.span 14 (by decide)).cover.trans
  apply sup_le _ le_rfl
  rw [closure_le]
  rintro _ ⟨j,_⟩
  exact Fin.elim0 j

theorem ColumnCertificate.factor (c : ColumnCertificate) (k : ℕ) (hk : k ≤ 14) :
    (L (B 6) (k+3)).relIndex (L (B 6) (k+2)) ≤ 2 ^ width k := by
  simpa only [Nat.card_fin] using (c.span k hk).bound (law 6)

theorem ColumnCertificate.upperThrough (c : ColumnCertificate) (k : ℕ) (hk : k ≤ 13) :
    (L (B 6) (k+3)).index ≤ 2 ^ budget k := by
  induction k with
  | zero => exact order_class_three.le
  | succ k ih =>
    rw [← relIndex_mul_index (lowerCentralSeries_antitone (show k+3 ≤ k.succ+3 by omega)),
        budget, pow_add]
    exact Nat.mul_le_mul (c.factor (k+1) (by omega)) (ih (by omega))

theorem upper_of_columns (c : ColumnCertificate) : Nat.card (B 6) ≤ 2^18191 := by
  have h := c.upperThrough 13 (by decide)
  rw [upper_addition, show 13+3=16 from rfl,c.terminates,index_bot] at h
  exact h

/-- Binary linear tests on blocks of successive quotients. No column data,
class bound, or conjectured order occurs in this interface. -/
structure BlockCertificate : Prop where
  w4 : Tests (B 6) 3 4 (Fin 280)
  w5to7 : Tests (B 6) 4 7 (Fin 4529)
  w8 : Tests (B 6) 7 8 (Fin 2805)
  w9to10 : Tests (B 6) 8 10 (Fin 6055)
  w11 : Tests (B 6) 10 11 (Fin 2094)
  w12 : Tests (B 6) 11 12 (Fin 1301)
  w13 : Tests (B 6) 12 13 (Fin 694)
  w14 : Tests (B 6) 13 14 (Fin 245)
  w15 : Tests (B 6) 14 15 (Fin 70)
  w16 : Tests (B 6) 15 16 (Fin 21)

theorem Tests.extend {G : Type*} [Group G] [Finite G] {i j r n : ℕ}
    (h : Tests G i j (Fin r)) (hij : i ≤ j)
    (prev : 2^n ≤ (L G i).index) : 2^(r+n) ≤ (L G j).index := by
  have hb := h.bound
  rw [Nat.card_fin] at hb
  rw [← relIndex_mul_index (lowerCentralSeries_antitone hij),pow_add]
  exact Nat.mul_le_mul hb prev

theorem lower_of_blocks (c : BlockCertificate) :
    2^18191 ≤ (L (B 6) 16).index := by
  have h4 := c.w4.extend (by decide) order_class_three.ge
  have h7 := c.w5to7.extend (by decide) h4
  have h8 := c.w8.extend (by decide) h7
  have h10 := c.w9to10.extend (by decide) h8
  have h11 := c.w11.extend (by decide) h10
  have h12 := c.w12.extend (by decide) h11
  have h13 := c.w13.extend (by decide) h12
  have h14 := c.w14.extend (by decide) h13
  have h15 := c.w15.extend (by decide) h14
  have h16 := c.w16.extend (by decide) h15
  have eq : 21+(70+(245+(694+(1301+(2094+(6055+(2805+(4529+(280+97))))))))) = 18191 := by decide
  rwa [eq] at h16

theorem lower_card_of_blocks (c : BlockCertificate) :
    2^18191 ≤ Nat.card (B 6) := by
  apply (lower_of_blocks c).trans
  rw [index_eq_card]
  exact Nat.card_le_card_of_surjective (q 16) (QuotientGroup.mk'_surjective _)

theorem order_of_certificates (c : ColumnCertificate) (w : BlockCertificate) :
    Nat.card (B 6) = 2^18191 :=
  le_antisymm (upper_of_columns c) (lower_card_of_blocks w)

theorem class_of_certificates (c : ColumnCertificate) (w : BlockCertificate) :
    Group.nilpotencyClass (B 6) = 16 := by
  have up := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp c.terminates
  apply le_antisymm up
  by_contra! hh
  have bot : L (B 6) 15 = ⊥ :=
    lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega)
  have low := w.w16.bound
  rw [Nat.card_fin, bot, relIndex_eq_one.mpr (show (⊥ : Subgroup (B 6)) ≤ _ from bot_le)] at low
  exact absurd low (by decide)

/-- Equality forces saturation at each intermediate step. -/
theorem factor_of_certificates (c : ColumnCertificate) (w : BlockCertificate)
    (k : ℕ) (hk : k ≤ 13) :
    (L (B 6) (k+3)).relIndex (L (B 6) (k+2)) = 2 ^ width k := by
  have complete : (L (B 6) (13+3)).index = 2^budget 13 := by
    rw [upper_addition,show 13+3=16 from rfl,c.terminates,index_bot,order_of_certificates c w]
  have exactAt (t : ℕ) (ht : t ≤ 13) : (L (B 6) (t+3)).index = 2^budget t := by
    induction ht using Nat.decreasingInduction with
    | self => exact complete
    | of_succ t ht ih =>
      apply le_antisymm (c.upperThrough _ ht.le)
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=width (t+1)) (by decide : 0 < 2))
      rw [← pow_add, ← budget, ← ih, ← relIndex_mul_index
        (lowerCentralSeries_antitone (show t+3 ≤ t.succ+3 by omega))]
      exact Nat.mul_le_mul_right _ (c.factor (t+1) (by omega))
  cases k with
  | zero =>
    rw [show 0+3=3 from rfl,show 0+2=2 from rfl, third_index,triple_count];rfl
  | succ k =>
    have eq := exactAt (k+1) hk
    rw [budget,pow_add,← relIndex_mul_index
      (lowerCentralSeries_antitone (show k+3 ≤ k.succ+3 by omega)),exactAt k (by omega)] at eq
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) eq
end Burnside

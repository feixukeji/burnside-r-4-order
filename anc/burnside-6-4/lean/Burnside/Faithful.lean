import Burnside.FirstHit
import Burnside.FirstRun
import Burnside.OrderTheorem

namespace Burnside.Model
open Binary Subgroup
attribute [local irreducible] data proposals build rank

lemma extend_seen {i j n r : ℕ} (le : i ≤ j)
    (v : 2^r ≤ (seen data j).relIndex (seen data i))
    (u : 2^n ≤ (seen data i).index) :
    2^(r+n) ≤ (seen data j).index := by
  rw [pow_add,←relIndex_mul_index (seen_le data le)]
  exact Nat.mul_le_mul v u

lemma first_index : 2^97 ≤ (seen data 3).index := by
  have v0 := early data (k:=0) (by decide)
  have v1 := early data (k:=1) (by decide)
  have v2 := early data (k:=2) (by decide)
  rw [show 0+1=1 from rfl,first_counts.1] at v0
  rw [show 1+1=2 from rfl,first_counts.2.1] at v1
  rw [show 2+1=3 from rfl,first_counts.2.2] at v2
  have init : 2^0 ≤ (seen data 0).index := Nat.pos_of_ne_zero FiniteIndex.index_ne_zero
  exact extend_seen (by decide) v2 (extend_seen (by decide) v1 (extend_seen (by decide) v0 init))

lemma by_target {i j r n : Nat} (h : (i,j,r) ∈ targets) (hij : i ≤ j)
    (prev : 2^n ≤ (seen data i).index) : 2^(r+n) ≤ (seen data j).index :=
  extend_seen hij (target_value h ▸ seen_bound data proposals (target_safe h)) prev

/-- This bound counts only coordinates in this particular affine image. -/
theorem image_bound : 2^18191 ≤ Nat.card (realize data).range := by
  have h4 := by_target (show (3,4,280) ∈ targets by decide) (by decide) first_index
  have h7 := by_target (show (4,7,4529) ∈ targets by decide) (by decide) h4
  have h8 := by_target (show (7,8,2805) ∈ targets by decide) (by decide) h7
  have h10 := by_target (show (8,10,6055) ∈ targets by decide) (by decide) h8
  have h11 := by_target (show (10,11,2094) ∈ targets by decide) (by decide) h10
  have h12 := by_target (show (11,12,1301) ∈ targets by decide) (by decide) h11
  have h13 := by_target (show (12,13,694) ∈ targets by decide) (by decide) h12
  have h14 := by_target (show (13,14,245) ∈ targets by decide) (by decide) h13
  have h15 := by_target (show (14,15,70) ∈ targets by decide) (by decide) h14
  have h16 := by_target (show (15,16,21) ∈ targets by decide) (by decide) h15
  have e : 21+(70+(245+(694+(1301+(2094+(6055+(2805+(4529+(280+97))))))))) = 18191 := by decide
  rw [e] at h16
  rw [←index_ker]
  exact h16.trans (index_antitone (ker_le_seen data 16))

theorem faithful_affine : Function.Injective (realize data) := by
  rw [←MonoidHom.ker_eq_bot_iff,←card_eq_one]
  let K := (realize data).ker
  have hk : Nat.card (B 6) ≤ K.index := by rw [order_B64,index_ker];exact image_bound
  apply le_antisymm _ Nat.card_pos
  apply Nat.le_of_mul_le_mul_left _ (show 0 < K.index from Nat.pos_of_ne_zero FiniteIndex.index_ne_zero)
  rw [index_mul_card,mul_one]
  exact hk

end Burnside.Model

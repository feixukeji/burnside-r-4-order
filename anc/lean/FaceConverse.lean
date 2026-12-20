import FaceCollapse

/-! A full-support face equation on the original arity implies a seed
in the additive notation of the weighted substitution theorem. -/
namespace Br4.Face
open Burnside Polar Finset
noncomputable section
variable {r : ℕ}
set_option maxHeartbeats 1600000

theorem of_rule (hr : 9 ≤ r) (odd : r%2=1) (U : SetOf r)
    (c : U.card=(if r%4=1 then 1 else 0)) (h : 4 ≤ r+U.card)
    (rule : faceRule r h) : Seed r := by
  have n : ¬exception (univ : SetOf r).card (U.card+1) (r-(univ : SetOf r).card) := by
    rw [card_univ,Fintype.card_fin,exception];split at c <;> omega
  have b : (univ : SetOf r).card%2=1 := by simpa
  have g := rule univ U (subset_univ _) b (by simp [Nat.add_assoc]) n
  have z := congrArg Additive.ofMul g
  rw [ofMul_prod,ofMul_one] at z
  refine ⟨U,c,fun k => ?_⟩
  apply Eq.trans _ z
  apply sum_congr rfl
  intro j m
  have a := vertex_face h (subset_univ U) (by omega) b j m
  simpa [rest] using a

end
end Br4.Face

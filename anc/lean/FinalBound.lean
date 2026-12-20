import OddProjection

namespace Br4.Odd
open Burnside Burnside.Binary
attribute [local instance] Eight.abK
attribute [local irreducible] proposals kept short long Eight.improved lastSystem
set_option exponentiation.threshold 14000

def finalSystem (j : Fin 7) := if j=6 then lastSystem else Eight.improved j

theorem count (j : Fin 7) : Lists.free (finalSystem j).piv Eight.number =
    if j=6 then 84 else Eight.budget j := by
  unfold finalSystem
  split
  · exact last_count
  · exact Eight.certified _

theorem sound (S : Subgroup Eight.K) (j : Fin 7) (prev : Eight.earlier S j) :
    Sound (Eight.modV S j) (finalSystem j) := by
  unfold finalSystem
  split
  · rename_i e
    subst j
    unfold lastSystem
    exact add_sound (Eight.mod_binary _ _) (Eight.improved_ok prev)
      ((Eight.mod_eval _ _ _).mpr (last_mem prev))
  · exact Eight.improved_ok prev

/-- The seven contributions are 90, 86, 85, 85, 85, 85 and 84. -/
theorem upper600 : full 7 7 ≤ 2^600 := by
  have h := Eight.from_systems finalSystem sound
  simp only [count] at h
  rwa [show (∑ j : Fin 7, if j=6 then 84 else Eight.budget j) = 600 by decide] at h

theorem exact600 : full 7 7 = 2^600 := le_antisymm upper600 eighth_lower_seven

theorem rank7_eight : Seven.factor 7 = 2^11891 := by
  rw [Seven.split,exact600,show Seven.proper 7 = 11291 by decide,←pow_add]

end Br4.Odd

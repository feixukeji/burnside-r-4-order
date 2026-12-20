import CommonEdge
import CommonRun

namespace Br4.Star
open Burnside Br4.Laws
variable {A : Type*} [Group A]

/-- Certificate for the common edges. Symbols 0,1,2,3 are c,b,l,u.
The last two coordinates of f play no role. -/
theorem edge_equality (e : ExpFour A) (f : Letter → A) :
    T (f 2) (f 1) (f 0) [f 3] * T (f 3) (f 1) (f 0) [f 2] *
      (correction.map (ordinary f)).prod ∈ L A 6 :=
  commuted commonCheck e f

theorem coincident_edges (e : ExpFour A) (f : Letter → A) (t : List A) (Y : Subgroup A)
    (deep : L A (6+t.length) ≤ Y)
    (repeated : ∀ z, admissible z → append (ordinary f z) t ∈ Y) :
    append (T (f 2) (f 1) (f 0) [f 3]) t *
      append (T (f 3) (f 1) (f 0) [f 2]) t ∈ Y :=
  common_tail commonCheck e f t Y deep repeated
end Br4.Star

import Precision
import RootSpan
import WeightedCubic

/-! Relations connecting two different repeated-letter spaces. The
degree-five prefix makes all three pure cubes zero in weight eight. -/
namespace Br4.Link
open Burnside Marks
variable {A : Type*} [Group A] {i : ℕ} {a u : A}

lemma right_add (hu : u ∈ L A i) (x y : A) :
    q (i+2) (bracket u (x*y)) = q (i+2) (bracket u x * bracket u y) := by
  rw [br_shear,map_mul,map_mul,q_kill.mpr (next_mem (next_mem hu x) y),mul_one,map_mul]
  exact (q_comm (next_mem hu y) (next_mem hu x) (by omega)).eq

lemma right_tail (hu : u ∈ L A i) (x y : A) (t : List A) :
    q (i+2+t.length) (act id (bracket u (x*y)) t) =
      q (i+2+t.length) (act id (bracket u x) t) *
      q (i+2+t.length) (act id (bracket u y) t) := by
  rw [act_congr _ _ (right_add hu x y)]
  exact act_mul_mod _ _ (next_mem hu x) (next_mem hu y) (by omega)

def triple (P : L A 4) (x y z : A) : ↥((L A 7).map (q 8)) :=
  ⟨q 8 (term P.val x y z),Subgroup.mem_map_of_mem _
    (next_mem (next_mem (next_mem P.property x) y) z)⟩

lemma add1 (P : L A 4) (x y b c : A) :
    triple P (x*y) b c = triple P x b c * triple P y b c :=
  Subtype.ext (right_tail P.property x y [b,c])
lemma add2 (P : L A 4) (b x y c : A) :
    triple P b (x*y) c = triple P b x c * triple P b y c :=
  Subtype.ext (right_tail (next_mem P.property b) x y [c])
lemma add3 (P : L A 4) (b c x y : A) :
    triple P b c (x*y) = triple P b c x * triple P b c y :=
  Subtype.ext ((right_add (next_mem (next_mem P.property b) c) x y).trans (map_mul _ _ _))

def shift (P x y : A) := term P x x y * (term P x y x * term P y x x)

/-- This supports elimination in one direction only. The word with
doubled x lies in a subgroup containing its counterpart with doubled y. -/
theorem exchange (e : ExpFour A) (ha : a ∈ L A 2) (b c x y : A) :
    let P := bracket (bracket a b) c
    q 8 (shift P x y) * q 8 (shift P y x) = 1 := by
  let T := (L A 7).map (q 8)
  letI : CommGroup T := {T.toGroup with
    mul_comm := by
      rintro ⟨_,u,hu,rfl⟩ ⟨_,v,hv,rfl⟩
      exact Subtype.ext (q_comm (k:=8) hu hv (by omega)).eq}
  let P : L A 4 := ⟨_,next_mem (next_mem ha b) c⟩
  have cube (z : A) : triple P z z z = 1 := by
    apply Subtype.ext
    exact q_kill.mpr (down (deep_prefix e ha b c z) (by decide : 8 ≤ 7+2))
  have h := cube (x*y)
  rw [add1,add2,add2,add3,add3,add3,add3,cube x,cube y,one_mul,mul_one] at h
  have eq : (triple P x x y * (triple P x y x * triple P y x x)) *
      (triple P y y x * (triple P y x y * triple P x y y)) = 1 := by
    refine Eq.trans ?_ h
    ac_rfl
  dsimp only
  unfold shift
  simp only [map_mul]
  exact congrArg Subtype.val eq

end Br4.Link

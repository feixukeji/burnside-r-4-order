import Burnside.AllUnits
import Burnside.Replay

namespace Burnside.Model
open Binary
attribute [local irreducible] Binary.bit topBit

lemma xor_zero_iff {x y : Nat} : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro e
    have h := congrArg (· ^^^ y) e
    simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using h
  · rintro rfl; exact Nat.xor_self _

lemma same {x y b : Nat} : x >>> b = y >>> b ↔ x ^^^ y < bit b := by
  rw [bit,←xor_zero_iff,←Nat.shiftRight_xor_distrib,Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))

def Close {a : ModelData} (k v : Nat) (z : V a) :=
  v >>> cap k = z.val >>> cap k

variable {a : ModelData} [Correct a] {k t v w : Nat} {u z : V a}

omit [Correct a] in
lemma Close.refl (k : Nat) (u : V a) : Close k u.val u := rfl

omit [Correct a] in
lemma Close.of_eq {v : Nat} (k : Nat) (e : v = u.val) : Close k v u := e.symm ▸ Close.refl _ _

omit [Correct a] in
lemma Close.zero (a : ModelData) (k : Nat) : Close k 0 (0 : V a) := rfl

omit [Correct a] in
lemma Close.add (h : Close k v u) (g : Close k w z) : Close k (v ^^^ w) (u+z) := by
  unfold Close at *
  rw [V.add,Nat.shiftRight_xor_distrib,Nat.shiftRight_xor_distrib,h,g]

omit [Correct a] in
lemma Close.down (h : Close k v u) (le : t ≤ k) : Close t v u :=
  same.mpr ((same.mp h).trans_le (bit_mono (cap_mono le)))

omit [Correct a] in
lemma Close.clipped (h : Close k v u) : Close k (clip k v) u := by
  rw [Close,clip,Nat.shiftLeft_shiftRight]
  exact h

lemma Close.change (h : Close k v u) (mem : z-u ∈ (filtration a).J k) : Close k v z := by
  rw [filtered,CharTwo.sub_eq_add,V.add] at mem
  exact Eq.trans h (same.mpr mem).symm

lemma Close.r (h : Close k v u) (c : Letter) : Close (k+1) (right a c v) (u * X a c) := by
  rw [mul_X,Close,rc_val,same,right,←linear_xor]
  apply linear_bound _ (same.mp h)
  intro i hi
  exact ((info a i (hi.trans_le (cap_le _))).2.2 c).1.trans_le
    (bit_mono (cap_mono (Nat.succ_le_succ (degree_le a hi))))

lemma Close.l (h : Close k v u) (c : Letter) : Close (k+1) (left a c v) (X a c * u) := by
  rw [X_mul,Close,lc_val,same,left,←linear_xor]
  apply linear_bound _ (same.mp h)
  intro i hi
  exact ((info a i (hi.trans_le (cap_le _))).2.2 c).2.trans_le
    (bit_mono (cap_mono (Nat.succ_le_succ (degree_le a hi))))

lemma Close.inv (h : Close k v u) (c : Letter) :
    Close k (v ^^^ left a c v ^^^ left a c (left a c v)) (rep a (xs a c)⁻¹ * u) := by
  rw [rep_neg,add_mul,add_mul,one_mul,pow_two,mul_assoc]
  exact (h.add ((h.l c).down (by omega))).add (((h.l c).l c).down (by omega))

@[simp] lemma frozen_store (f : Letter → Nat) (i : Letter) : frozen (store f) i = f i := by
  simp [frozen,store,Binary.get,Array.getD_eq_getD_getElem?]

end Burnside.Model

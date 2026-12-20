import ListsCalc
import Substitution

/-! A free initial translation realizes a list as a product of augmentation
increments. This uses the entire checked rank-six affine group, not a
class assumption about the group being tested. -/
namespace Br4.Lists
open Burnside Burnside.Model Subgroup

variable {r i : ℕ} {a : ModelData} [Correct a] [Stable a]
attribute [local irreducible] Binary.bit topBit data

def projectLayer (r i : ℕ) : ↥(L (B r) i) →* layer r i :=
  ((q (i+1)).restrict (L (B r) i)).codRestrict (layer r i)
    (fun y => mem_map_of_mem _ y.property)

lemma project_onto (r i : ℕ) : Function.Surjective (projectLayer r i) := by
  rintro ⟨_,u,hu,rfl⟩
  exact ⟨⟨u,hu⟩,rfl⟩

def raw (i : ℕ) (f : B r →* Aff (rep a)) : ↥(L (B r) i) →* XorRow where
  toFun y := ⟨((f y.val).m 0).val >>> cap (i+1)⟩
  map_one' := by
    apply XorRow.ext
    simp only [coe_one,map_one,Aff.one_m,V.zero,Nat.zero_shiftRight,XorRow.one]
  map_mul' := by
    intro u v
    apply XorRow.ext
    simp only [coe_mul,map_mul,XorRow.mul,← Nat.shiftRight_xor_distrib]
    have h := Aff.translation_sub (checks a).toConditions.ideal
      (map_L f u.property) (map_L f v.property) (show i+1 ≤ i+(i+1) by omega) 0
    rw [filtered,CharTwo.sub_eq_add,V.add,V.add] at h
    exact same.mpr h

lemma raw_kernel (f : B r →* Aff (rep a)) :
    (projectLayer r i).ker ≤ (raw i f).ker := by
  intro u hu
  have h : u.val ∈ L (B r) (i+1) :=
    q_kill.mp (congrArg Subtype.val (MonoidHom.mem_ker.mp hu))
  rw [MonoidHom.mem_ker]
  apply XorRow.ext
  change ((f u.val).m 0).val >>> cap (i+1) = 0
  rw [Nat.shiftRight_eq_div_pow]
  have he := filtered.mp (Aff.translation_lower (checks a).toConditions.ideal (map_L f h) 0)
  rw [Binary.bit] at he
  exact Nat.div_eq_of_lt he

noncomputable def read (i : ℕ) (f : B r →* Aff (rep a)) : layer r i →* XorRow :=
  (projectLayer r i).liftOfRightInverse (Function.surjInv (project_onto r i))
    (Function.rightInverse_surjInv _) ⟨raw i f,raw_kernel f⟩

lemma read_project (f : B r →* Aff (rep a)) (u : L (B r) i) :
    read i f (projectLayer r i u) = raw i f u :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u

def trans (a : ModelData) [Correct a] : Aff (rep a) := ⟨fun _ => 1,1⟩
def actor (a : ModelData) [Correct a] (j : Letter) : Aff (rep a) := ⟨0,xs a j⟩

omit [Stable a] in
lemma pure (v : Aff (rep a)) (hv : v.g = 1) (j : Letter) :
    (bracket v (actor a j)).g = 1 ∧
    (bracket v (actor a j)).m 0 = v.m 0 * X a j := by
  have h : (bracket v (actor a j)).g = 1 := by
    simp [bracket,hv]
  refine ⟨h,?_⟩
  rw [Aff.comm_m,h,show (actor a j).g = xs a j from rfl,inc_x,hv]
  simp [Cubic.inc,CharTwo.add_self_eq_zero]

omit [Stable a] in
lemma eval_feed (w : W) (v : Aff (rep a)) (hv : v.g = 1) {k u : ℕ}
    (hu : Close (k+1) u (v.m 0)) :
    Close (k+w.length+1) (feed a k u w) ((comb (actor a) v w).m 0) := by
  induction w generalizing v k u with
  | nil => exact hu
  | cons j w ih =>
    have hm := pure v hv j
    have t := (hu.r j).clipped
    rw [←hm.2] at t
    rw [feed,List.length_cons,show k+(w.length+1)+1=k+1+w.length+1 by omega]
    exact ih _ hm.1 t

def probe (a : ModelData) [Correct a] [Stable a] (n : ℕ) : B (n+1) →* Aff (rep a) :=
  lift (Model.exponent a) fun i : Fin (n+1) =>
    if i.val=n then trans a else actor a ⟨i.val%6,by omega⟩

def label (n : ℕ) (i : Letter) : Fin (n+1) := ⟨i.val % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
def combAt (n : ℕ) (w : W) : B (n+1) :=
  comb (fun j => x (label n j)) (x (Fin.last n)) w

lemma map_comb {A D : Type*} [Group A] [Group D] (f : A →* D) (xs : Letter → A)
    (ys : Letter → D) (w : W) (g : A) (h : ∀ j ∈ w, f (xs j) = ys j) :
    f (comb xs g w) = comb ys (f g) w := by
  induction w generalizing g with
  | nil => rfl
  | cons j w ih =>
    change f (comb xs (bracket g (xs j)) w) = _
    rw [ih _ (fun k hk => h k (by simp [hk])),br_map,h j (by simp)]
    rfl

lemma eval_combAt (a : ModelData) [Correct a] [Stable a] {n : ℕ} {w : W}
    (h : ∀ j ∈ w, j.val < n) :
    probe a n (combAt n w) = comb (actor a) (trans a) w := by
  unfold combAt
  rw [map_comb _ _ (actor a)]
  · simp [probe]
  intro j hj
  have v : (label n j).val = j.val := Nat.mod_eq_of_lt (by have := h j hj; omega)
  simp only [probe,lift_x,v,if_neg (h j hj).ne]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt j.isLt)

lemma combAt_mem (n : ℕ) (w : W) (hw : w.length = n) : combAt n w ∈ L (B (n+1)) n := by
  simpa [hw,combAt] using comb_mem (fun j => x (label n j)) w (all_zero (x (Fin.last n)))

lemma read_combAt (a : ModelData) [Correct a] [Stable a] {n : ℕ} {w : W}
    (h : ∀ j ∈ w, j.val < n) (hw : w.length = n) :
    read n (probe a n) (projectLayer _ _ ⟨combAt n w,combAt_mem n w hw⟩) =
      XorRow.mk (value a n w) := by
  rw [read_project]
  apply XorRow.ext
  change ((probe a n (combAt n w)).m 0).val >>> cap (n+1) = _
  rw [eval_combAt a h]
  have t := eval_feed (a:=a) w (trans a) rfl (k:=0) (u:=unit) (Close.refl _ (1 : V a))
  rw [zero_add,hw] at t
  exact t.symm

end Br4.Lists

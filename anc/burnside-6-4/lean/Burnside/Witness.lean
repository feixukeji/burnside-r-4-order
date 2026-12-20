import Burnside.Affine

/-! Precise bridge from finite translation witnesses to true group factors.
No statement in this file assumes the order or nilpotency class of B. -/

namespace Burnside
open Cubic
variable {G R : Type*} [Group G] [Ring R] [CharP R 2] [Finite G]
    {ρ : G →* R} {f : Filtration R} {xs : Letter → G} {a b r : ℕ}

/-- The first letter and remaining letters of a left-normed commutator. -/
structure Label where
  first : Letter
  tail : List Letter

def Label.read {A : Type*} [Group A] (l : Label) (ys : Letter → A) :=
  comb ys (ys l.first) l.tail

theorem Label.weight (l : Label) {A : Type*} [Group A] (ys : Letter → A) :
    l.read ys ∈ L A l.tail.length := by
  simpa [Label.read] using comb_mem ys l.tail (all_zero (ys l.first))

omit [Finite G] in
theorem Label.map (l : Label) {A : Type*} [Group A] (ys : Letter → A)
    (p : A →* G) : p (l.read ys) = l.read (fun i => p (ys i)) := by
  have h (z : A) (w : List Letter) :
      p (comb ys z w) = comb (fun i => p (ys i)) (p z) w := by
    induction w generalizing z with
    | nil => rfl
    | cons x t ih =>
      change p (comb ys (bracket z (ys x)) t) = _
      rw [ih,br_map];rfl
  exact h _ _

/-- The dual is a left inverse on the selected translation vectors,
factoring through the filtration cutoff. a,b are manuscript weights. -/
structure Rows (ρ : G →* R) (xs : Letter → G) (f : Filtration R) (a b r : ℕ) where
  label : Fin r → Label
  interval : ∀ i, a ≤ (label i).tail.length+1 ∧ (label i).tail.length+1 ≤ b
  dual : (Letter → R) →+ (Fin r → ZMod 2)
  ignores : ∀ v, (∀ i, v i ∈ f.J b) → dual v = 0
  leftInverse : ∀ i j, dual (((label i).read (Aff.letter ρ xs)).m) j = if i=j then 1 else 0

lemma Rows.test (s : Checks ρ xs f) (w : Rows ρ xs f (a+1) b r)
    (hb : b ≤ a+(a+1)) : Tests (B 6) a b (Fin r) := by
  let φ := Aff.realize s
  let F : ↥(L (B 6) a) →* Coordinates (Fin r) 2 := {
    toFun := fun y i => Multiplicative.ofAdd (w.dual (φ y.val).m i)
    map_one' := by
      funext i
      have h : (φ 1).m = 0 := by rw [map_one];rfl
      change Multiplicative.ofAdd (w.dual (φ 1).m i) = 1
      rw [h,map_zero];rfl
    map_mul' := by
      intro u v
      have H := w.ignores ((φ u.val * φ v.val).m - ((φ u.val).m + (φ v.val).m))
        (fun i => Aff.translation_sub s.toConditions.ideal
          (map_L φ u.property) (map_L φ v.property) hb i)
      rw [map_sub,sub_eq_zero,map_add] at H
      funext j
      simp only [Subgroup.coe_mul,map_mul,H,Pi.add_apply,ofAdd_add,Pi.mul_apply] }
  refine ⟨F,?_,?_⟩
  · intro u hu
    change u.val ∈ L (B 6) b at hu
    have h := w.ignores (φ u.val).m
      (Aff.translation_lower s.toConditions.ideal (map_L φ hu))
    rw [MonoidHom.mem_ker]
    funext j
    change Multiplicative.ofAdd (w.dual (φ u.val).m j) = 1
    rw [h]; rfl
  · intro i
    have hi := (w.interval i).1
    have hm : (w.label i).read x ∈ L (B 6) a :=
      down ((w.label i).weight x) (by omega)
    refine ⟨⟨_,hm⟩,?_⟩
    have e : (fun j => φ (x j)) = Aff.letter ρ xs := funext (Aff.realize_x s)
    funext j
    change Multiplicative.ofAdd (w.dual (φ ((w.label i).read x)).m j) = _
    rw [Label.map,e,w.leftInverse,unitVector]
    split <;> rfl

/-- Required rows after weight three, with disjoint multi-weight blocks. -/
structure AffineCertificate (ρ : G →* R) (xs : Letter → G) (f : Filtration R) where
  checks : Checks ρ xs f
  w4 : Rows ρ xs f 4 4 280
  w5to7 : Rows ρ xs f 5 7 4529
  w8 : Rows ρ xs f 8 8 2805
  w9to10 : Rows ρ xs f 9 10 6055
  w11 : Rows ρ xs f 11 11 2094
  w12 : Rows ρ xs f 12 12 1301
  w13 : Rows ρ xs f 13 13 694
  w14 : Rows ρ xs f 14 14 245
  w15 : Rows ρ xs f 15 15 70
  w16 : Rows ρ xs f 16 16 21

theorem AffineCertificate.blocks (w : AffineCertificate ρ xs f) : BlockCertificate :=
  ⟨w.w4.test w.checks (by decide),w.w5to7.test w.checks (by decide),
   w.w8.test w.checks (by decide),w.w9to10.test w.checks (by decide),
   w.w11.test w.checks (by decide),w.w12.test w.checks (by decide),
   w.w13.test w.checks (by decide),w.w14.test w.checks (by decide),
   w.w15.test w.checks (by decide),w.w16.test w.checks (by decide)⟩

/-- Conditional on the two mathematical witness records. -/
theorem reduction (c : ColumnCertificate) (w : AffineCertificate ρ xs f) :
    Nat.card (B 6) = 2^18191 ∧ Group.nilpotencyClass (B 6) = 16 :=
  ⟨order_of_certificates c w.blocks,class_of_certificates c w.blocks⟩

end Burnside

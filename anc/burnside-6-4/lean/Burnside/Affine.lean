import Burnside.Checks
import Burnside.Order

namespace Burnside
open Subgroup Cubic
variable {G R : Type*} [Group G] [Ring R]

structure Aff (ρ : G →* R) where
  m : Letter → R
  g : G

namespace Aff
variable {ρ : G →* R}

private def op (u v : Aff ρ) : Aff ρ :=
  ⟨fun i => u.m i * ρ v.g + v.m i, u.g*v.g⟩
private def unit (ρ : G →* R) : Aff ρ := ⟨0,1⟩
private def inverse (u : Aff ρ) : Aff ρ :=
  ⟨fun i => -u.m i * ρ u.g⁻¹, u.g⁻¹⟩

@[ext] lemma ext {u v : Aff ρ} (hm : ∀ i,u.m i = v.m i) (hg : u.g = v.g) : u=v := by
  cases u;cases v;exact Aff.mk.injEq _ _ _ _ |>.mpr ⟨funext hm,hg⟩

instance : Group (Aff ρ) where
  mul := op
  one := unit ρ
  inv := inverse
  one_mul := by intro a;change op (unit _) a = a;ext <;> simp [op,unit]
  mul_one := by intro a;change op a (unit _) = a;ext <;> simp [op,unit]
  mul_assoc := by
    intro a b c
    change op (op a b) c = op a (op b c)
    ext <;> simp [op,mul_assoc,add_mul,add_assoc]
  inv_mul_cancel := by
    intro a
    change op (inverse a) a = unit _
    ext <;> simp [op,unit,inverse,mul_assoc,← map_mul]

@[simp] lemma mul_g (u v : Aff ρ) : (u*v).g = u.g*v.g := rfl
@[simp] lemma mul_m (u v : Aff ρ) (i : Letter) :
    (u*v).m i = u.m i * ρ v.g + v.m i := rfl
@[simp] lemma one_g : (1 : Aff ρ).g = 1 := rfl
@[simp] lemma one_m (i : Letter) : (1 : Aff ρ).m i = 0 := rfl
@[simp] lemma inv_g (u : Aff ρ) : u⁻¹.g = u.g⁻¹ := rfl
@[simp] lemma inv_m (u : Aff ρ) (i : Letter) : u⁻¹.m i = -u.m i * ρ u.g⁻¹ := rfl

def actor (ρ : G →* R) : Aff ρ →* G where
  toFun := g
  map_one' := rfl
  map_mul' _ _ := rfl

def letter (ρ : G →* R) (xs : Letter → G) (i : Letter) : Aff ρ :=
  ⟨fun j => if i=j then 1 else 0,xs i⟩

variable [CharP R 2] {xs : Letter → G} {f : Filtration R}

theorem exponent [Finite G] (s : Checks ρ xs f) : ExpFour (Aff ρ) := by
  intro z
  have hc := criterion s.toConditions z.g
  apply ext
  · intro i
    have hF := (cube_iff _).mp hc
    have hn : ρ z.g ^ 3 + ρ z.g ^ 2 + 1 + ρ z.g = 0 := by
      have aux := congrArg (fun v => v * ρ z.g) hF
      simp only [F,add_mul,← pow_succ,← map_mul ρ z.g⁻¹ z.g,inv_mul_cancel,map_one,one_mul,zero_mul] at aux
      simpa only [pow_two] using aux
    calc
      _ = z.m i * (ρ z.g ^ 3 + ρ z.g ^ 2 + 1 + ρ z.g) := by
        simp only [pow_succ,pow_zero,mul_m,one_m];noncomm_ring
      _ = _ := by rw [hn,mul_zero,one_m]
  · change actor ρ (z^4) = 1
    rw [map_pow]
    exact s.faithful (by rw [map_one]; exact fourth hc)

def realize [Finite G] (s : Checks ρ xs f) : B 6 →* Aff ρ :=
  lift (exponent s) (letter ρ xs)

@[simp] lemma realize_x [Finite G] (s : Checks ρ xs f) (i : Letter) :
    realize s (x i) = letter ρ xs i := lift_x _ _ _

theorem comm_m (u v : Aff ρ) (i : Letter) :
    (bracket u v).m i = u.m i * inc ρ v.g + v.m i * inc ρ u.g +
      (v*u).m i * inc ρ (bracket u v).g := by
  have e := congrArg (fun z : Aff ρ => z.m i)
    (show (v*u)*bracket u v = u*v by unfold bracket; group)
  simp only [mul_m] at e
  rw [eq_sub_iff_add_eq'.mpr e]
  simp only [inc, mul_m,CharTwo.sub_eq_add]
  noncomm_ring
  simp [CharTwo.two_eq_zero]
end Aff

namespace Aff
variable [CharP R 2] {ρ : G →* R} {f : Filtration R}
    {xs : Letter → G} {u v : Aff ρ} {k : ℕ}

lemma actor_lower (h0 : ∀ a, inc ρ a ∈ f.J 1)
    (hu : u ∈ L (Aff ρ) k) : inc ρ u.g ∈ f.J (k+1) :=
  map_deg f h0 k (map_L (actor ρ) hu)

/-- All words in the filtration, including products and inverses. -/
lemma translation_lower (h0 : ∀ a, inc ρ a ∈ f.J 1)
    (hu : u ∈ L (Aff ρ) k) (i : Letter) : u.m i ∈ f.J k := by
  induction k generalizing u with
  | zero => exact f.zero _
  | succ k ih =>
    refine lc_induct (p:=fun z => z.m i ∈ f.J (k+1)) u hu ?_ (by simp) ?_ ?_
    · intro a ha b
      have t := actor_lower h0 (next_mem ha b)
      rw [comm_m]
      exact (f.J _).add_mem ((f.J _).add_mem (f.mul (ih ha) (h0 _))
        (f.left (actor_lower h0 ha) _)) (f.left (f.down (Nat.le_succ _) t) _)
    · intro a b _ _ ha hb
      rw [mul_m];exact (f.J _).add_mem (f.right ha _) hb
    · intro a _ ha
      rw [inv_m];exact f.right ((f.J _).neg_mem ha) _

lemma translation_sub (h0 : ∀ a, inc ρ a ∈ f.J 1)
    (hu : u ∈ L (Aff ρ) k) (hv : v ∈ L (Aff ρ) k)
    {b : ℕ} (hb : b ≤ k+(k+1)) (i : Letter) :
    (u*v).m i - (u.m i + v.m i) ∈ f.J b := by
  have eq : (u*v).m i - (u.m i + v.m i) = u.m i * inc ρ v.g := by
    rw [mul_m,add_sub_add_right_eq_sub,CharTwo.sub_eq_add,inc,mul_add,mul_one]
  rw [eq]
  exact f.times (translation_lower h0 hu i) (actor_lower h0 hv) hb

/-- The error in the actor update in (17). Here k is the old weight minus one. -/
theorem actor_precision (h0 : ∀ a, inc ρ a ∈ f.J 1) (hu : u ∈ L (Aff ρ) k)
    (x : Aff ρ) (p : ℕ) (hp : p ≤ k) :
    inc ρ (bracket u x).g -
      ρ (x.g)⁻¹ * (inc ρ u.g * inc ρ x.g + inc ρ x.g * inc ρ u.g)
      ∈ f.J (k+p+3) := by
  have hm := actor_lower h0 hu
  have hi : inc ρ (u.g)⁻¹ ∈ f.J (k+1) := by rw [inv_inc]; exact f.left hm _
  have hz : inc ρ u.g * inc ρ x.g + inc ρ x.g * inc ρ u.g ∈ f.J (k+2) :=
    (f.J _).add_mem (f.mul (i:=k+1) (j:=1) hm (h0 x.g)) (f.times (h0 x.g) hm (by omega))
  have e' (t : R) : ρ (u.g)⁻¹*t+t = inc ρ (u.g)⁻¹*t := by rw [inc,add_mul,one_mul]
  rw [show (bracket u x).g = bracket u.g x.g from br_map (actor ρ) _ _, br_exact,
    mul_assoc,CharTwo.sub_eq_add,e']
  exact f.times hi (f.left hz _) (by omega)

/-- The discarded translation correction in (17) belongs to the claimed cutoff. -/
theorem translation_precision (h0 : ∀ a, inc ρ a ∈ f.J 1) (hu : u ∈ L (Aff ρ) k)
    (x : Aff ρ) (p : ℕ) (hp : p ≤ k) (i : Letter) :
    (bracket u x).m i - (u.m i * inc ρ x.g +
        x.m i * (inc ρ u.g + inc ρ (bracket u x).g)) ∈ f.J (k+p+2) := by
  have h1 := actor_lower h0 hu
  have h2 := actor_lower h0 (next_mem hu x)
  have h3 := translation_lower h0 hu i
  rw [comm_m, mul_m,mul_add, ← add_assoc (u.m i * inc ρ x.g),
    add_sub_add_left_eq_sub]
  have e : x.m i * ρ u.g + u.m i = x.m i * inc ρ u.g + u.m i + x.m i := by
    rw [inc,mul_add,mul_one];simp only [add_assoc,add_left_comm (x.m i),CharTwo.add_self_eq_zero,add_zero]
  rw [e, add_mul,add_sub_cancel_right]
  exact f.times ((f.J k).add_mem (f.left (f.down (Nat.le_succ _) h1) _) h3) h2 (by omega)
end Aff
end Burnside

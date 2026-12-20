import Burnside.Parity
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.NoncommRing

/-! Characteristic-two identities for the cubic criterion. No exponent
law for the generated group is presumed. -/
namespace Burnside
open Subgroup
namespace Cubic
variable {G R : Type*} [Group G] [Ring R] [CharP R 2]
variable (ρ : G →* R)

def inc (g : G) : R := ρ g + 1
def cube (g : G) : Prop := inc ρ g ^ 3 = 0
def F (g : G) : R := ρ g ^ 2 + ρ g + ρ g⁻¹ + 1
def E (g : G) (t : R) : R := ρ g * t * ρ g + ρ g⁻¹ * t + t * ρ g⁻¹ + t
def D (X p : R) := X^2*p + X*p*X + p*X^2
def Sandwich (p : R) := ∀ a, p*a*p = 0
def Balanced (y : R) := ∀ a, y*a*y^2 = y^2*a*y

variable {ρ} {g h x y : G} {p : R}

lemma inc_add : 1 + inc ρ g = ρ g := by rw [inc,add_comm (ρ g),CharTwo.add_cancel_left]

lemma inc_mul (g h : G) :
    inc ρ (g*h) = inc ρ g * inc ρ h + inc ρ g + inc ρ h := by
  simp only [inc,map_mul,mul_add,add_mul,one_mul,mul_one]
  rw [show ρ g * ρ h + ρ h + (ρ g + 1) + (ρ g+1) + (ρ h+1) = ρ g * ρ h + 1 by
        rw [CharTwo.add_cancel_right,add_assoc,CharTwo.add_cancel_left]]

lemma inc_sq (g : G) : inc ρ (g^2) = inc ρ g ^ 2 := by
  rw [pow_two,inc_mul,CharTwo.add_cancel_right,pow_two]

omit [CharP R 2] in
lemma unit_cancel (g : G) (t : R) : ρ g*t=0 ↔ t=0 := by
  constructor
  · intro ht
    have key := congrArg (fun u => ρ g⁻¹*u) ht
    simpa only [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul,mul_zero] using key
  · intro ht;rw [ht,mul_zero]

lemma cube_iff (g : G) : cube ρ g ↔ F ρ g = 0 := by
  have eq : ρ g * F ρ g = inc ρ g ^ 3 := by
    rw [F, pow_succ (inc ρ g) 2, ← inc_sq, inc, inc,map_pow]
    simp only [mul_add, add_mul,one_mul,mul_one, ← map_mul ρ g g⁻¹, mul_inv_cancel,
      map_one,pow_two,mul_assoc]
    abel
  rw [← unit_cancel (ρ:=ρ) g (F ρ g),eq]
  rfl

lemma inv_formula (h : cube ρ g) : ρ g⁻¹ = 1 + inc ρ g + inc ρ g ^ 2 := by
  have e := (cube_iff g).mp h
  rw [F] at e
  rw [← inc_sq,inc,inc,map_pow,← CharTwo.add_eq_zero]
  calc
    _ = (ρ g ^ 2 + ρ g + ρ g⁻¹ + 1) + (1+1) := by abel
    _ = 0 := by rw [e,CharTwo.add_self_eq_zero,add_zero]

lemma fourth (h : cube ρ g) : ρ (g^4) = 1 := by
  have a : inc ρ (g^4) = 0 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,inc_sq,inc_sq,← pow_mul,show 2*2=3+1 by decide,
        pow_succ, show inc ρ g ^3=0 from h,zero_mul]
  exact CharTwo.add_eq_zero.mp a

lemma trace (h : cube ρ g) : ρ g + ρ g⁻¹ = inc ρ g ^ 2 := by
  rw [inv_formula h, ← add_assoc, ← add_assoc, ← show ρ g + 1 = inc ρ g from rfl,
    CharTwo.add_self_eq_zero,zero_add]

omit [CharP R 2] in
lemma sSand (h : cube ρ g) (bal : Balanced (inc ρ g)) : Sandwich (inc ρ g^2) := by
  intro a
  rw [show (inc ρ g)^2 * a = inc ρ g * (inc ρ g * a) by simp [pow_two,mul_assoc],
    mul_assoc,bal,← mul_assoc,← mul_assoc,← pow_succ', show inc ρ g ^3=0 from h,zero_mul,zero_mul]

omit [CharP R 2] in
lemma square_zero (hp : Sandwich p) : p*p=0 := by simpa using hp 1

lemma mul_self_inc (hp : Sandwich (inc ρ x)) : ρ x * ρ x = 1 := by
  have v := square_zero hp
  rw [← pow_two, ← inc_sq, inc, map_pow,pow_two] at v
  exact CharTwo.add_eq_zero.mp v

lemma inv_mark (hp : Sandwich (inc ρ x)) : ρ x⁻¹ = ρ x := by
  calc
    ρ x⁻¹ = ρ x⁻¹*(ρ x*ρ x) := by rw [mul_self_inc hp,mul_one]
    _ = ρ x := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

lemma E_step (hg : cube ρ g) (hp : Sandwich (inc ρ x)) :
    F ρ (g*x) = E ρ g (inc ρ x) := by
  let t := inc ρ x
  have hs : ρ g^2 + ρ g = ρ g⁻¹ + 1 := by
    rw [← CharTwo.add_eq_zero, ← add_assoc]
    exact (cube_iff g).mp hg
  have expansion : F ρ (g*x) =
      F ρ g + (ρ g^2 + ρ g)*t + ρ g*t*ρ g + t*ρ g⁻¹ + ρ g*(t*ρ g*t) := by
    rw [F,F,mul_inv_rev,map_mul,map_mul,inv_mark hp,← inc_add (g:=x) (ρ:=ρ)]
    unfold t
    noncomm_ring
  rw [expansion,(cube_iff g).mp hg,hs, show t*ρ g*t = 0 from hp _,mul_zero,add_zero]
  unfold t E
  noncomm_ring

lemma D_eq_E (hg : cube ρ g) (p : R) : E ρ g p = D (inc ρ g) p := by
  let X := inc ρ g
  have H : ∀ (x : R), (1+x)*p*(1+x)+(1+x+x^2)*p+p*(1+x+x^2)+p =
      D x p + (p+p)+(p+p)+(x*p+x*p)+(p*x+p*x) := by
    intro x;unfold D;noncomm_ring
  rw [E,inv_formula hg]
  calc
    _ = (1+X)*p*(1+X)+(1+X+X^2)*p+p*(1+X+X^2)+p := by
      rw [inc_add (ρ:=ρ) (g:=g)]
    _ = _ := by rw [H];simp only [CharTwo.add_self_eq_zero,add_zero]; rfl

lemma E_transfer (hy : cube ρ y) (bal : Balanced (inc ρ y)) (g : G) :
    E ρ (g*y) (inc ρ y^2) * ρ y⁻¹ = E ρ g (inc ρ y^2) := by
  let Y := inc ρ y
  let t := Y^2
  have h1 : ρ y * t = t := by
    change ρ y * inc ρ y^2 = inc ρ y^2
    have e : (ρ y + 1)*inc ρ y^2=0 := by
      change inc ρ y * inc ρ y ^ 2 = 0
      rw [← pow_succ']
      exact hy
    rw [add_mul,one_mul] at e
    exact CharTwo.add_eq_zero.mp e
  have h2 : t * ρ y = t := by
    have e : t*(ρ y+1)=0 := by
      change inc ρ y ^ 2 * inc ρ y = 0
      rw [← pow_succ];exact hy
    rw [mul_add,mul_one] at e
    exact CharTwo.add_eq_zero.mp e
  have can : ρ y*ρ y⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have h3 : t*ρ y⁻¹ = t := by
    calc
      _ = (t*ρ y)*ρ y⁻¹ := by rw [h2]
      _ = t := by rw [mul_assoc,can,mul_one]
  change E ρ (g*y) t * ρ y⁻¹ = E ρ g t
  rw [E,mul_inv_rev,map_mul,map_mul,add_mul,add_mul,add_mul,
    mul_assoc (ρ g) (ρ y) t,h1,mul_assoc _ (ρ g*ρ y) (ρ y⁻¹),
    mul_assoc (ρ g) (ρ y) (ρ y⁻¹),can,mul_one,
    mul_assoc _ t (ρ y⁻¹),h3,← mul_assoc t (ρ y⁻¹),h3]
  have eq : Y*ρ g⁻¹*t = t*ρ g⁻¹*Y := bal _
  rw [inv_formula hy, E]
  change ρ g * t * ρ g + (1+Y+t)*ρ g⁻¹*t + t*ρ g⁻¹*(1+Y+t) + t = _
  calc
    _ = ρ g*t*ρ g+ρ g⁻¹*t+t*ρ g⁻¹+t + (Y*ρ g⁻¹*t+t*ρ g⁻¹*Y)
         + (t*ρ g⁻¹*t+t*ρ g⁻¹*t) := by noncomm_ring
    _ = _ := by rw [eq,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,add_zero,add_zero]

end Cubic

namespace Cubic
variable {G R : Type*} [Group G] [Ring R] [CharP R 2]
    {ρ : G →* R} {u v z : G} {a b X : R}

def conj (ρ : G →* R) (g : G) (p : R) : R := ρ g⁻¹ * p * ρ g
def Traced (ρ : G →* R) (X t : R) : Prop := ∀ g, D X (conj ρ g t) = 0

omit [CharP R 2] in
lemma trace_add (ha : Traced ρ X a) (hb : Traced ρ X b) :
    Traced ρ X (a+b) := by
  intro g
  rw [show conj ρ g (a+b) = conj ρ g a + conj ρ g b by simp [conj,mul_add,add_mul],
    show D X (conj ρ g a + conj ρ g b) = D X (conj ρ g a) + D X (conj ρ g b)
      by unfold D;noncomm_ring,ha,hb,add_zero]

omit [CharP R 2] in
lemma trace_conj (ha : Traced ρ X a) (z : G) : Traced ρ X (conj ρ z a) := by
  intro g
  simpa [conj,mul_assoc] using ha (z*g)

omit [CharP R 2] in
lemma sandwich_cross (ha : Sandwich a) (r s u v w : R) :
    r*a*s * u * (v*a*w) = 0 := by
  rw [show r*a*s*u*(v*a*w) = r*(a*(s*u*v)*a)*w by noncomm_ring,ha,mul_zero,zero_mul]

omit [CharP R 2] in
lemma sandwich_both (ha : Sandwich a) (z : G) :
    Sandwich (a + conj ρ z a) := by
  intro b
  unfold conj
  rw [add_mul,mul_add,add_mul,add_mul,ha]
  have c := sandwich_cross ha 1 1 b (ρ z⁻¹) (ρ z)
  have d := sandwich_cross ha (ρ z⁻¹) (ρ z) b 1 1
  simp only [mul_one,one_mul] at c d
  rw [c,d,sandwich_cross ha,zero_add,zero_add]

lemma br_inc (ha : Sandwich (inc ρ u)) (z : G) :
    inc ρ (bracket u z) = inc ρ u + conj ρ z (inc ρ u) := by
  have h := sandwich_cross ha 1 1 1 (ρ z⁻¹) (ρ z)
  simp only [one_mul,mul_one] at h
  have p : ρ z⁻¹ * ρ u * ρ z = 1 + conj ρ z (inc ρ u) := by
    simp only [conj,inc,mul_add,mul_one,add_mul,← map_mul ρ z⁻¹ z,inv_mul_cancel,map_one]
    rw [add_comm _ (1:R),CharTwo.add_cancel_left]
  change ρ (bracket u z)+1 = _
  rw [bracket,map_mul,map_mul,map_mul,inv_mark ha,
    mul_assoc, mul_assoc, ← mul_assoc (ρ z⁻¹),p]
  calc
    _ = (1+inc ρ u)*(1+conj ρ z (inc ρ u))+1 := by rw [inc_add (g:=u)]
    _ = _ := by
      unfold conj
      rw [add_mul,one_mul,mul_add,mul_one,h,add_zero]
      rw [show 1 + ρ z⁻¹ * inc ρ u * ρ z + inc ρ u + 1 =
          inc ρ u + ρ z⁻¹ * inc ρ u * ρ z + (1+1) by abel,CharTwo.add_self_eq_zero,add_zero]

lemma trace_seed (h : ∀ g, D X (ρ g + ρ g⁻¹) = 0)
    (hu : cube ρ u) : Traced ρ X (inc ρ (u^2)) := by
  rw [inc_sq,← trace hu]
  intro g
  have e := h (g⁻¹*u*g)
  simpa [conj,mul_add,add_mul,mul_assoc] using e

lemma even_step (hy : cube ρ v) (bal : Balanced (inc ρ v)) (hu : cube ρ u)
    (h1 : cube ρ (u*v)) (h3 : cube ρ (u*v^3)) : cube ρ (u*v^2) := by
  have ht : Sandwich (inc ρ (v^2)) := by rw [inc_sq];exact sSand hy bal
  rw [show u*v^3 = u*v*v^2 by rw [mul_assoc,← pow_succ'],cube_iff,E_step h1 ht,inc_sq] at h3
  rw [cube_iff,E_step hu ht,inc_sq,← E_transfer hy bal,h3,zero_mul]

end Cubic
end Burnside

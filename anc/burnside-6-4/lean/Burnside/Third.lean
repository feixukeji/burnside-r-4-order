import Burnside.Tests
import Mathlib.Tactic.Ring

/-! An independent, entirely kernel-checked determination through weight three.
The lower witnesses live in the 4 by 4 upper unitriangular group over F₂. -/
namespace Burnside
open Subgroup
variable {G : Type*} [Group G]

theorem hallWitt (x y z : G) :
    (y⁻¹ * bracket (bracket x y⁻¹) z * y) *
    (z⁻¹ * bracket (bracket y z⁻¹) x * z) *
    (x⁻¹ * bracket (bracket z x⁻¹) y * x) = 1 := by
  simp [bracket,mul_assoc]

lemma br_conj_mod {i j k : ℕ} {x y z : G} (hx : x ∈ L G i) (hy : y ∈ L G j)
    (hz : z ∈ L G k) {t : ℕ} (ht : t ≤ i+j+k+3) :
    q t (y⁻¹ * bracket (bracket x y⁻¹) z * y) =
      q t (bracket (bracket y x) z) := by
  have h1 := br_weight hx ((L G j).inv_mem hy)
  have hc := q_comm (k:=t) hy (br_weight h1 hz) (by omega)
  rw [map_mul,map_mul,map_inv,hc.inv_mul_cancel]
  let u := bracket y x
  let v := bracket u y⁻¹
  have hv : v ∈ L G (j+i+1+j+1) := br_weight (br_weight hy hx) ((L G j).inv_mem hy)
  have hvz := (q_kill (k:=t)).mpr (down (br_weight hv hz) (by omega))
  have hcomm := q_comm (k:=t) hv (br_weight (br_weight hy hx) hz) (by omega)
  rw [show bracket x y⁻¹ = u*v by unfold v u bracket; group, br_mul,
    map_mul, map_mul, map_mul, map_inv, hvz,mul_one]
  exact hcomm.inv_mul_cancel

lemma jacobi_mod {i j k : ℕ} {x y z : G} (hx : x ∈ L G i) (hy : y ∈ L G j)
    (hz : z ∈ L G k) {t : ℕ} (ht : t ≤ i+j+k+3) :
    q t (bracket (bracket y x) z) * q t (bracket (bracket z y) x) *
    q t (bracket (bracket x z) y) = 1 := by
  rw [← br_conj_mod hx hy hz ht, ← br_conj_mod hy hz hx (by omega),
    ← br_conj_mod hz hx hy (by omega), ← map_mul,← map_mul,hallWitt,map_one]

abbrev Triple (d : ℕ) := {w : Fin d × Fin d × Fin d // w.1 < w.2.1 ∧ w.1 ≤ w.2.2}
def triWord {d : ℕ} (w : Triple d) : B d :=
  bracket (bracket (x w.val.1) (x w.val.2.1)) (x w.val.2.2)

theorem triple_spans (d : ℕ) : Spans 2 (triWord (d:=d)) := by
  apply ((pair_spans d).step (law d) (generated d)).replace
    (fun t => next_mem (br_base _ _) _)
  rintro ⟨⟨⟨i,j⟩,h⟩,k⟩
  change i < j at h
  change ∃ l : List (Triple d), q 3 (bracket (bracket (x i) (x j)) (x k)) =
    q 3 (l.map triWord).prod
  by_cases hik : i ≤ k
  · exact ⟨[⟨(i,j,k),h,hik⟩],by simp [triWord]⟩
  have hki := lt_of_not_ge hik
  refine ⟨[⟨(k,i,j),hki,(hki.trans h).le⟩, ⟨(k,j,i),hki.trans h,hki.le⟩],?_⟩
  let t (a b c : Fin d) := bracket (bracket (x a) (x b)) (x c)
  have flip (a b c : Fin d) : q 3 (t a b c) = q 3 (t b a c) := by
    have w := (q_kill (k:=3)).mpr (sq_two (law d) (br_base (x a) (x b)))
    rw [map_pow,pow_two] at w
    unfold t
    rw [← br_swap (x a) (x b), br_map, br_map (q 3) (bracket (x a) (x b))⁻¹,
        map_inv, inv_eq_of_mul_eq_one_left w]
  have inv (a b c : Fin d) : (q 3 (t a b c))⁻¹ = q 3 (t a b c) := by
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_two,← map_pow,q_kill]
    exact down (sq_shift (law d) 1 (next_mem (br_base _ _) _)) (by decide)
  have e := jacobi_mod (t:=3) (i:=0) (j:=0) (k:=0) (mem_top (x j))
      (mem_top (x i)) (mem_top (x k)) (by decide)
  change q 3 (t i j k) * q 3 (t k i j) * q 3 (t j k i) = 1 at e
  rw [flip j k i] at e
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,map_mul]
  exact inv_eq_of_mul_eq_one_right (by rw [mul_assoc] at e; exact e) |>.symm.trans (inv i j k) |>.symm

theorem triple_count : Nat.card (Triple 6) = 70 := by
  rw [Nat.card_eq_fintype_card]
  decide


namespace UT
abbrev F := ZMod 2
structure T where
  a : F
  b : F
  c : F
  d : F
  e : F
  f : F
  deriving DecidableEq

def op (u v : T) : T :=
  ⟨u.a+v.a, u.b+v.b, u.c+v.c, u.d+v.d+u.a*v.b, u.e+v.e+u.b*v.c,
    u.f+v.f+u.a*v.e+u.d*v.c⟩

def rev (u : T) : T :=
  ⟨-u.a,-u.b,-u.c,-u.d+u.a*u.b,-u.e+u.b*u.c,
    -u.f+u.a*u.e+u.d*u.c-u.a*u.b*u.c⟩

def idT : T := ⟨0,0,0,0,0,0⟩

instance : Group T where
  one := idT
  mul := op
  inv := rev
  one_mul := by intro a; change op idT a = a; simp [op,idT]
  mul_one := by intro a; change op a idT = a; simp [op,idT]
  mul_assoc := by
    intro a b c
    change op (op a b) c = op a (op b c)
    simp only [op,T.mk.injEq]
    repeat' apply And.intro
    all_goals ring
  inv_mul_cancel := by
    intro a
    change op (rev a) a = idT
    simp only [op,rev,idT,T.mk.injEq]
    repeat' apply And.intro
    all_goals ring

lemma exponent : ExpFour T := by
  rintro ⟨a,b,c,d,e,f⟩
  rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_two,pow_two]
  change op (op _ _) (op _ _) = idT
  revert a b c d e f; decide

lemma comm (u v : T) : bracket u v =
    ⟨0,0,0,u.a*v.b-v.a*u.b,u.b*v.c-v.b*u.c,
      u.a*v.e+u.d*v.c-v.a*u.e-v.d*u.c-(u.a+v.a)*(u.b*v.c-v.b*u.c)⟩ := by
  change op (op (op (rev u) (rev v)) u) v = _
  simp only [op,rev,T.mk.injEq]
  repeat' apply And.intro
  all_goals ring

lemma third (u v w : T) : (bracket (bracket u v) w).f =
    (u.a*v.b-v.a*u.b)*w.c - w.a*(u.b*v.c-v.b*u.c) := by
  simp [comm]

lemma in_second {u : T} (hu : u ∈ L T 1) : u.a=0 ∧ u.b=0 ∧ u.c=0 := by
  refine lc_induct (p:=fun y => y.a=0 ∧ y.b=0 ∧ y.c=0) (i:=0) u hu ?_ ⟨rfl,rfl,rfl⟩ ?_ ?_
  · intro a _ b; simp [comm]
  · intro x y _ _ hx hy
    change (op x y).a=0 ∧ (op x y).b=0 ∧ (op x y).c=0
    simp [op,hx,hy]
  · intro x _ hx
    change (rev x).a=0 ∧ (rev x).b=0 ∧ (rev x).c=0
    simp [rev,hx]

lemma in_third {u : T} (hu : u ∈ L T 2) : u.d=0 ∧ u.e=0 := by
  refine lc_induct (p:=fun y => y.d=0 ∧ y.e=0) (i:=1) u hu ?_ ⟨rfl,rfl⟩ ?_ ?_
  · intro a ha b; simp [comm,in_second ha]
  · intro x y hx _ mx my
    change (op x y).d=0 ∧ (op x y).e=0
    simp [op,in_second (down hx (show 1≤2 by decide)),mx,my]
  · intro x hx mx
    change (rev x).d=0 ∧ (rev x).e=0
    simp [rev,in_second (down hx (show 1≤2 by decide)),mx]

lemma in_fourth {u : T} (hu : u ∈ L T 3) : u=1 := by
  refine lc_induct (p:=fun y => y=1) (i:=2) u hu ?_ rfl ?_ ?_
  · intro a ha b; simp [comm,in_second (down ha (show 1≤2 by decide)),in_third ha];rfl
  · intro a b _ _ ha hb; rw [ha,hb,mul_one]
  · intro a _ ha; rw [ha,inv_one]

def pattern {d : ℕ} (p : Triple d) (l : Fin d) : T :=
  let a := p.val.1
  let b := p.val.2.1
  let c := p.val.2.2
  ⟨if l=a then 1 else 0, if l=(if a=c then a else b) then 1 else 0,
    if l=(if a=c then b else c) then 1 else 0,0,0,0⟩

def coords (d : ℕ) : ↥(L (B d) 2) →* Coordinates (Triple d) 2 where
  toFun z p := Multiplicative.ofAdd (lift exponent (pattern p) z.val).f
  map_one' := by
    funext p
    simp only [Subgroup.coe_one,map_one]; rfl
  map_mul' a b := by
    funext p
    let f := lift exponent (pattern p)
    change Multiplicative.ofAdd (f (a.val*b.val)).f =
      Multiplicative.ofAdd (f a.val).f * Multiplicative.ofAdd (f b.val).f
    rw [map_mul,← ofAdd_add]
    apply congrArg
    change (op (f a.val) (f b.val)).f = _
    have ha := map_L f a.property
    simp [op, in_second (down ha (show 1≤2 by decide)),in_third ha]

lemma pattern_value {d : ℕ} (p q : Triple d) :
    (bracket (bracket (pattern q p.val.1) (pattern q p.val.2.1))
      (pattern q p.val.2.2)).f = if p=q then 1 else 0 := by
  obtain ⟨⟨i,j,k⟩,hij,hik⟩ := p
  obtain ⟨⟨a,b,c⟩,hab,hac⟩ := q
  change i < j at hij
  change i ≤ k at hik
  change a < b at hab
  change a ≤ c at hac
  rw [third]
  simp only [pattern,Subtype.mk.injEq,Prod.mk.injEq]
  split_ifs <;> first | omega | simp

lemma test (d : ℕ) : Tests (B d) 2 3 (Triple d) := by
  refine ⟨coords d, ?_, ?_⟩
  · intro u hu
    change u.val ∈ L (B d) 3 at hu
    rw [MonoidHom.mem_ker]
    funext p
    change Multiplicative.ofAdd (lift exponent (pattern p) u.val).f = 1
    rw [in_fourth (map_L _ hu)]
    rfl
  · intro p
    refine ⟨⟨triWord p,(triple_spans _).mem _⟩,?_⟩
    funext t
    simp only [coords,MonoidHom.coe_mk,OneHom.coe_mk,triWord,br_map,lift_x,pattern_value,unitVector]
    split <;> rfl
end UT

theorem third_index (d : ℕ) :
    (L (B d) 3).relIndex (L (B d) 2) = 2 ^ Nat.card (Triple d) :=
  le_antisymm ((triple_spans d).bound (law d)) (UT.test d).bound

theorem order_class_three : (L (B 6) 3).index = 2^97 := by
  rw [← relIndex_mul_index (lowerCentralSeries_antitone (show 2≤3 by decide)),
    third_index,triple_count, ← relIndex_mul_index (lowerCentralSeries_antitone (show 1≤2 by decide)),
    pairs_index,pair_count,ab_index]
  decide

end Burnside

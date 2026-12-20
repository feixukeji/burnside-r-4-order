import Burnside.Spanning

/-! Lower certificates can be given by binary tests on subgroups.
A unit vector can be witnessed by a product of input words. -/
namespace Burnside
open Subgroup
noncomputable section

variable {G : Type*} [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ℕ}

theorem coordinates_onto {G : Type*} [Group G] {m : ℕ} [NeZero m]
    (f : G →* Coordinates ι m) (hit : ∀ t, ∃ y, f y = unitVector t) :
    Function.Surjective f := by
  let a := combine (unitVector (m:=m) (ι:=ι)) (fun _ => coords_exponent _)
  have hid : a = MonoidHom.id _ := units_ext (fun i => combine_unit _ _ i)
  intro z
  have hz : a z ∈ f.range := by
    change (∏ t, unitVector t ^ (Multiplicative.toAdd (z t)).val) ∈ f.range
    apply Subgroup.prod_mem
    exact fun t _ => f.range.pow_mem (hit t) _
  rw [hid] at hz
  exact hz

def Tests (G : Type*) [Group G] (i j : ℕ) (ι : Type*) [DecidableEq ι] : Prop :=
  ∃ f : ↥(L G i) →* Coordinates ι 2, (L G j).subgroupOf (L G i) ≤ f.ker ∧
    ∀ t, ∃ y, f y = unitVector t

theorem Tests.bound [Finite G] (h : Tests G i j ι) :
    2 ^ Nat.card ι ≤ (L G j).relIndex (L G i) := by
  obtain ⟨f,ker,hit⟩ := h
  let g := QuotientGroup.lift _ f ker
  unfold relIndex
  rw [index_eq_card, ← coordinates_card]
  apply Nat.card_le_card_of_surjective g
  exact coordinates_onto g (fun t => by
    obtain ⟨y,hy⟩ := hit t
    exact ⟨y,hy⟩)

def PairIndex (d : ℕ) := { p : Fin d × Fin d // p.1 < p.2 }
-- Supply instances without unfolding the type in users.
instance (d : ℕ) : DecidableEq (PairIndex d) := by unfold PairIndex; infer_instance
instance (d : ℕ) : Fintype (PairIndex d) := by unfold PairIndex; infer_instance

def pair {d : ℕ} (p : PairIndex d) : B d :=
  bracket (x p.val.1) (x p.val.2)

lemma pair_spans (d : ℕ) : Spans 1 (pair (d:=d)) := by
  have base : Spans 0 (x (d:=d)) :=
    ⟨fun _ => mem_top _, by rw [generated,top_sup_eq]; exact le_top⟩
  apply (base.step (law d) (generated d)).reduce (fun _ => br_base _ _)
  rintro ⟨k,l⟩
  rcases lt_trichotomy k l with h|h|h
  · apply (show closure _ ≤ _ from le_sup_left)
    exact subset_closure ⟨⟨(k,l),h⟩,rfl⟩
  · subst k
    simp [bracket]
  · apply (show closure _ ≤ _ from le_sup_left)
    change bracket (x k) (x l) ∈ _
    rw [← br_swap]
    apply Subgroup.inv_mem
    exact subset_closure ⟨⟨(l,k),h⟩,rfl⟩

private structure Triangle where
  a : ZMod 2
  b : ZMod 2
  z : ZMod 2
  deriving DecidableEq

private theorem char_two (a : ZMod 2) : a+a = 0 := by
  revert a; decide

private def times (u v : Triangle) : Triangle := ⟨u.a+v.a,u.b+v.b,u.z+v.z+u.a*v.b⟩
private def inverse (u : Triangle) : Triangle := ⟨u.a,u.b,u.z+u.a*u.b⟩
private def idT : Triangle := ⟨0,0,0⟩

private instance : Group Triangle where
  one := idT
  mul := times
  inv := inverse
  one_mul := by
    intro x
    change times idT x = x
    simp [times,idT]
  mul_one := by
    intro x
    change times x idT = x
    simp [times,idT]
  mul_assoc := by
    intro a b c
    change times (times a b) c = times a (times b c)
    simp only [times,Triangle.mk.injEq,add_mul,mul_add]
    exact ⟨by ac_rfl, by ac_rfl, by ac_rfl⟩
  inv_mul_cancel := by
    intro a
    change times (inverse a) a = idT
    simp only [times,inverse,idT,Triangle.mk.injEq,char_two,true_and]
    rw [show a.z+a.a*a.b+a.z+a.a*a.b = (a.z+a.a*a.b)+(a.z+a.a*a.b) by ac_rfl, char_two]

private theorem triangle_law : ExpFour Triangle := by
  intro x
  rw [show (4:ℕ)=2*2 from rfl, pow_mul,pow_two,pow_two]
  change times (times x x) (times x x) = idT
  simp [times,idT,char_two]

private theorem triangle_br (u v : Triangle) :
    bracket u v = ⟨0,0,u.a * v.b + u.b * v.a⟩ := by
  rcases u with ⟨a,b,c⟩; rcases v with ⟨d,e,f⟩
  revert a b c d e f; decide

private theorem center_tri {u : Triangle} (hu : u ∈ L Triangle 1) :
    u.a=0 ∧ u.b=0 := by
  refine lc_induct (p:=fun t => t.a=0 ∧ t.b=0) (i:=0) u hu ?_ ⟨rfl,rfl⟩ ?_ ?_
  · intro a _ b
    rw [triangle_br]
    exact ⟨rfl,rfl⟩
  · intro a b _ _ ha hb
    change a.a+b.a=0 ∧ a.b+b.b=0
    simp [ha,hb]
  · intro a _ ha
    exact ha

private theorem tri_bot {u : Triangle} (hu : u ∈ L Triangle 2) : u = 1 := by
  refine lc_induct (p:=fun t => t=1) (i:=1) u hu ?_ rfl ?_ ?_
  · intro a ha b
    rw [triangle_br, (center_tri ha).1, (center_tri ha).2,zero_mul,zero_add,zero_mul]
    rfl
  · intro a b _ _ ha hb
    rw [ha,hb,mul_one]
  · intro a _ ha
    rw [ha,inv_one]

private def proj {d : ℕ} (p : PairIndex d) (k : Fin d) : Triangle :=
  ⟨if k=p.val.1 then 1 else 0, if k=p.val.2 then 1 else 0, 0⟩

private def detect (d : ℕ) : ↥(L (B d) 1) →* Coordinates (PairIndex d) 2 where
  toFun z p := Multiplicative.ofAdd (lift triangle_law (proj p) z.val).z
  map_one' := by
    funext p
    simp only [Subgroup.coe_one, map_one]
    rfl
  map_mul' a b := by
    funext p
    let f := lift triangle_law (proj p)
    change Multiplicative.ofAdd (f (a.val*b.val)).z =
      Multiplicative.ofAdd (f a.val).z * Multiplicative.ofAdd (f b.val).z
    rw [map_mul,← ofAdd_add]
    apply congrArg
    change (f a.val).z+(f b.val).z+(f a.val).a*(f b.val).b = _
    rw [(center_tri (map_L f a.property)).1,zero_mul,add_zero]

theorem pairs_lower (d : ℕ) : Tests (B d) 1 2 (PairIndex d) := by
  refine ⟨detect d, ?_, ?_⟩
  · intro g hg
    change g.val ∈ L (B d) 2 at hg
    rw [MonoidHom.mem_ker]
    funext p
    change Multiplicative.ofAdd (lift triangle_law (proj p) g.val).z = 1
    rw [tri_bot (map_L _ hg)]
    rfl
  · rintro ⟨⟨i,j⟩,h⟩
    change i<j at h
    refine ⟨⟨bracket (x i) (x j),br_base _ _⟩, ?_⟩
    funext p
    obtain ⟨⟨k,l⟩,hk⟩ := p
    change k<l at hk
    simp only [detect, MonoidHom.coe_mk, OneHom.coe_mk,br_map,lift_x,triangle_br,proj,unitVector]
    have rev : i≠l ∨ j≠k := by omega
    change Multiplicative.ofAdd ((if i=k then 1 else 0)*(if j=l then 1 else 0) +
      (if i=l then 1 else 0)*(if j=k then 1 else 0) : ZMod 2) = _
    have eq : ((⟨(i,j),h⟩ : PairIndex d) = ⟨(k,l),hk⟩) ↔ i=k ∧ j=l :=
      by constructor
         · intro hp; have hh : (i,j) = (k,l) := congrArg Subtype.val hp; simpa using hh
         · rintro ⟨rfl,rfl⟩; rfl
    simp only [eq]
    rcases rev with h'|h' <;> by_cases a : i=k <;> by_cases b : j=l <;> simp [h',a,b] <;> omega

theorem pairs_index (d : ℕ) :
    (L (B d) 2).relIndex (L (B d) 1) = 2 ^ Nat.card (PairIndex d) :=
  le_antisymm ((pair_spans d).bound (law d)) (pairs_lower d).bound

theorem pair_count : Nat.card (PairIndex 6) = 15 := by
  rw [Nat.card_eq_fintype_card]
  decide

end
end Burnside

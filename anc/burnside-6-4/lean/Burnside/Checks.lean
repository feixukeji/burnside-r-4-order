import Burnside.Filtration

/-! From substitutions on a finite binary algebra to the hypotheses
of the cubic criterion. All group elements are handled by the proof. -/
namespace Burnside.Cubic
open Subgroup
variable {G R : Type*} [Group G] [Ring R]
    {ρ : G →* R} {xs : Letter → G} {f : Filtration R}

private def conjugate (ρ : G →* R) (g : G) : R ≃+* R where
  toFun a := ρ g⁻¹ * a * ρ g
  invFun a := ρ g * a * ρ g⁻¹
  left_inv a := by
    dsimp only
    rw [← mul_assoc, ← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul,mul_assoc,
        ← map_mul,mul_inv_cancel,map_one,mul_one]
  right_inv a := by
    dsimp only
    rw [← mul_assoc, ← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul,mul_assoc,
        ← map_mul,inv_mul_cancel,map_one,mul_one]
  map_mul' a b := by
    have e : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    simp only [mul_assoc, ← mul_assoc (ρ g) (ρ g⁻¹),e,one_mul]
  map_add' a b := by simp [mul_add,add_mul]

lemma balanced_move (p : R ≃+* R) (z : R) (h : Balanced z) : Balanced (p z) := by
  intro t
  obtain ⟨a,rfl⟩ := p.surjective t
  simpa only [map_mul,map_pow] using congrArg p (h a)

lemma restrict_subst [Finite G] (gen : closure (Set.range xs) = ⊤)
    (faithful : Function.Injective ρ) (ys : Letter → G)
    (p : R ≃+* R) (hp : ∀ i, p (ρ (xs i)) = ρ (ys i)) :
    ∃ a : G ≃* G, Saves (cube ρ) a ∧ ∀ i, a (xs i) = ys i := by
  have all (u : G) : ∃ v : G, p (ρ u) = ρ v := by
    apply positive_induction (fun u => ∃ v, p (ρ u) = ρ v) _ _ _
      (show u ∈ closure (Set.range xs) by rw [gen];exact mem_top _)
    · rintro _ ⟨i,rfl⟩;exact ⟨_,hp i⟩
    · exact ⟨1, by simp⟩
    · rintro _ _ _ _ ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a*b, by simp only [map_mul,ha,hb]⟩
  choose a ha using all
  have inj : Function.Injective a := fun u v e => faithful (p.injective (by rw [ha,ha,e]))
  let k : G ≃* G := {
    Equiv.ofBijective a ⟨inj,Finite.surjective_of_injective inj⟩ with
    map_mul' := by
      intro u v
      apply faithful
      change ρ (a (u*v)) = ρ (a u * a v)
      simp only [← ha,map_mul] }
  refine ⟨k,?_,fun j => faithful ((ha (xs j)).symm.trans (hp j))⟩
  intro u
  change (ρ (a u)+1)^3=0 ↔ (ρ u + 1)^3=0
  rw [← ha, ← map_one p, ← map_add,← map_pow,map_eq_zero_iff p p.injective,map_one]

/-- Table conditions for the cubic identity. A finite group of units can be
given as any faithful monoid representation. -/
structure Checks (ρ : G →* R) (xs : Letter → G) (f : Filtration R) : Prop where
  gen : closure (Set.range xs) = ⊤
  faithful : Function.Injective ρ
  ideal : ∀ i, inc ρ (xs i) ∈ f.J 1
  perm : ∀ σ : Equiv.Perm Letter, ∃ p : R ≃+* R, ∀ i, p (ρ (xs i)) = ρ (xs (σ i))
  neg : ∀ i, ∃ p : R ≃+* R, ∀ k, p (ρ (xs k)) = ρ (if k=i then (xs i)⁻¹ else xs k)
  shear : ∀ i j : Letter, i ≠ j → ∃ p : R ≃+* R, ∀ k, p (ρ (xs k)) =
      ρ (if k=i then xs i * xs j else xs k)
  star : ∃ σ : R →+ R, σ 1=1 ∧ (∀ u v, σ (u*v)=σ v * σ u) ∧
    (∀ i, σ (ρ (xs i))=ρ ((xs i)⁻¹)) ∧ ∀ a, D (inc ρ (xs 0)) (a + σ a)=0
  basic : cube ρ (xs 0)
  sandwich : Balanced (inc ρ (xs 0))

lemma move0 (p : R ≃+* R) {x y : G} (h : p (ρ x) = ρ y)
    (c : cube ρ x) : cube ρ y := by
  have t := congrArg p (show (ρ x+1)^3=0 from c)
  simpa only [map_pow,map_add,map_one,h,map_zero] using t

lemma specialize_mark (s : Checks ρ xs f) (y : G) (h : Mark xs y) :
    cube ρ y ∧ Balanced (inc ρ y) := by
  obtain ⟨a,i,v,hv,rfl⟩ := h
  obtain ⟨p,hp⟩ := s.perm (Equiv.swap 0 i)
  have hg : ∃ r : R ≃+* R, r (ρ (xs 0)) = ρ (xs i*v) := by
    rcases hv with rfl | ⟨j,hj,rfl⟩
    · exact ⟨p,by simpa using hp 0⟩
    obtain ⟨q,hq⟩ := s.shear i j (Ne.symm hj)
    exact ⟨p.trans q,by simp [hp,hq]⟩
  obtain ⟨r,hr⟩ := hg
  let t := r.trans (conjugate ρ a)
  have he : t (ρ (xs 0)) = ρ (a⁻¹*(xs i*v)*a) := by
    change ρ a⁻¹*r (ρ (xs 0))*ρ a = _
    simp only [hr,map_mul]
  refine ⟨move0 t he s.basic,?_⟩
  simpa only [inc,map_add,map_one,he] using balanced_move t _ s.sandwich

variable [Finite G] [CharP R 2]

lemma Checks.toConditions (s : Checks ρ xs f) : Conditions ρ xs f := by
  constructor
  · constructor
    · exact s.gen
    · intro i
      apply s.faithful
      rw [fourth (specialize_mark s _ ⟨1,i,1,Or.inl rfl,by simp⟩).1,map_one]
    · intro i
      obtain ⟨p,hp⟩ := s.perm (Equiv.swap 0 i)
      obtain ⟨a,h,e⟩ := restrict_subst s.gen s.faithful _ p hp
      exact ⟨a,h,by simpa using e 0⟩
    · intro i
      obtain ⟨p,hp⟩ := s.neg i
      obtain ⟨a,h,e⟩ := restrict_subst s.gen s.faithful
        (fun k => if k=i then (xs i)⁻¹ else xs k) p hp
      exact ⟨a,h,fun k hk => by simp [e,hk], by simp [e]⟩
    · intro i j hij
      obtain ⟨p,hp⟩ := s.shear i j hij
      obtain ⟨a,h,e⟩ := restrict_subst s.gen s.faithful
        (fun k => if k=i then xs i*xs j else xs k) p hp
      exact ⟨a,h,fun k hk => by simp [e,hk], by simp [e]⟩
  · intro a
    apply positive_induction (fun u => inc ρ u ∈ f.J 1) _ _ _
      (show a ∈ closure (Set.range xs) by rw [s.gen];exact mem_top _)
    · rintro _ ⟨i,rfl⟩;exact s.ideal i
    · simp [inc,CharTwo.add_self_eq_zero]
    · intro u v _ _ hu hv
      rw [inc_mul]
      exact (f.J 1).add_mem ((f.J 1).add_mem (f.right hu _) hu) hv
  · exact specialize_mark s
  · obtain ⟨σ,h1,hm,hx,hd⟩ := s.star
    intro u
    have hh : σ (ρ u) = ρ u⁻¹ := by
      apply positive_induction (fun g => σ (ρ g) = ρ g⁻¹) _ _ _
        (show u ∈ closure (Set.range xs) by rw [s.gen];exact mem_top _)
      · rintro _ ⟨i,rfl⟩;exact hx i
      · simp [h1]
      · intro a b _ _ ha hb
        rw [map_mul,hm,ha,hb,mul_inv_rev,map_mul]
    rw [←hh]
    exact hd _

theorem all_words (s : Checks ρ xs f) : ∀ u, (ρ u - 1)^3 = 0 := by
  intro u; rw [CharTwo.sub_eq_add];exact criterion s.toConditions u

end Burnside.Cubic

import Burnside.Abelian
import Burnside.Difference

namespace Burnside
open Subgroup

variable {G : Type*} [Group G] {i : ℕ} {ι κ δ : Type*}

/-- Generation in γ_(i+1) modulo γ_(i+2). Redundancy is allowed. -/
structure Spans (i : ℕ) (f : ι → G) : Prop where
  mem : ∀ t, f t ∈ L G i
  cover : L G i ≤ closure (Set.range f) ⊔ L G (i+1)

lemma Spans.reduce {f : ι → G} {g : κ → G} (s : Spans i f)
    (m : ∀ k, g k ∈ L G i)
    (express : ∀ t, f t ∈ closure (Set.range g) ⊔ L G (i+1)) : Spans i g := by
  refine ⟨m, s.cover.trans (sup_le ?_ le_sup_right)⟩
  rw [closure_le]
  rintro _ ⟨t,rfl⟩
  exact express t

lemma Spans.replace {f : ι → G} {g : κ → G} (s : Spans i f)
    (m : ∀ k, g k ∈ L G i)
    (express : ∀ t, ∃ l : List κ, q (i+1) (f t) = q (i+1) (l.map g).prod) : Spans i g := by
  apply s.reduce m
  intro t
  obtain ⟨l,hl⟩ := express t
  apply mem_sup_of_normal_right.mpr
  refine ⟨(l.map g).prod, ?_, _, q_eq.mp hl.symm, by group⟩
  apply Subgroup.list_prod_mem
  intro z hz
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
  exact subset_closure ⟨k,rfl⟩

lemma br_product_left {a b z : G} {H : Subgroup G}
    (le : L G (i+2) ≤ H) (ha : a ∈ L G i)
    (u : bracket a z ∈ H) (v : bracket b z ∈ H) : bracket (a*b) z ∈ H := by
  rw [br_mul, show b⁻¹ * bracket a z * b = bracket a z * bracket (bracket a z) b
    by unfold bracket; group]
  exact H.mul_mem (H.mul_mem u (le (next_mem (next_mem ha z) b))) v

lemma br_product_right {a b z : G} {H : Subgroup G}
    (le : L G (i+2) ≤ H) (hz : z ∈ L G i)
    (u : bracket z a ∈ H) (v : bracket z b ∈ H) : bracket z (a*b) ∈ H := by
  rw [br_shear]
  exact H.mul_mem v (H.mul_mem u (le (next_mem (next_mem hz a) b)))

lemma generate_positive {s : Set G} (h : ExpFour G) (p : G → Prop)
    (hp : ∀ g ∈ s, p g) (h1 : p 1)
    (hm : ∀ a b, a ∈ closure s → b ∈ closure s → p a → p b → p (a*b))
    {g : G} (hg : g ∈ closure s) : p g := by
  refine Subgroup.closure_induction (p:=fun g _ => p g) hp h1 hm ?_ hg
  intro x hx px
  rw [inv_cube h,show x^3 = x*x*x by simp [pow_succ]]
  exact hm _ _ ((closure s).mul_mem hx hx) hx (hm _ _ hx hx px px) px

/-- A proof that the raw columns of the next level span. -/
lemma Spans.step {f : ι → G} {y : δ → G} (s : Spans i f)
    (h : ExpFour G) (gen : closure (Set.range y) = ⊤) :
    Spans (i+1) (fun p : ι × δ => bracket (f p.1) (y p.2)) := by
  refine ⟨fun p => next_mem (s.mem _) _, ?_⟩
  let H := closure (Set.range (fun p : ι × δ => bracket (f p.1) (y p.2))) ⊔ L G (i+2)
  have le : L G (i+2) ≤ H := le_sup_right
  have sub : closure (Set.range f) ≤ L G i := by
    rw [closure_le]
    rintro _ ⟨k,rfl⟩
    exact s.mem k
  have all (u : G) (hu : u ∈ L G i) (z : G) : bracket u z ∈ H := by
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_right.mp (s.cover hu)
    refine br_product_left le (sub ha) ?_ (le (next_mem hb _))
    apply generate_positive h (fun x => bracket x z ∈ H) _ _ _ ha
    · rintro _ ⟨k,rfl⟩
      apply generate_positive h (fun w => bracket (f k) w ∈ H) _ _ _
        (show z ∈ closure (Set.range y) by rw [gen]; exact mem_top _)
      · rintro _ ⟨j,rfl⟩
        exact (show closure _ ≤ H from le_sup_left) (subset_closure ⟨(k,j),rfl⟩)
      · simp [bracket]
      · exact fun _ _ _ _ => br_product_right le (s.mem k)
    · simp [bracket]
    · exact fun _ _ hx _ => br_product_left le (sub hx)
  rw [Burnside.step]
  apply commutator_le.mpr
  intro u hu z _
  change ⁅u,z⁆ ∈ H
  simpa only [br_inv,inv_inv] using all u⁻¹ ((L G i).inv_mem hu) z⁻¹

theorem layer_card (G : Type*) [Group G] (i j : ℕ) :
    (L G j).relIndex (L G i) = Nat.card ((L G i).map (q j)) := by
  let f := (q (G:=G) j).restrict (L G i)
  have ker : f.ker = (L G j).subgroupOf (L G i) := by
    rw [MonoidHom.ker_restrict, QuotientGroup.ker_mk']
  have ran : f.range = (L G i).map (q j) := by
    change ((q j).comp (L G i).subtype).range = _
    rw [MonoidHom.range_comp,subtype_range]
  unfold relIndex
  rw [index_eq_card,← ker,← ran]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv

lemma Spans.bound [Fintype ι] {f : ι → G} (s : Spans (i+1) f) (e : ExpFour G) :
    (L G (i+2)).relIndex (L G (i+1)) ≤ 2 ^ Nat.card ι := by
  rw [layer_card]
  let K := (L G (i+1)).map (q (i+2))
  let v : ι → K := fun t => ⟨_,mem_map_of_mem _ (s.mem t)⟩
  letI : CommGroup K := { K.toGroup with
    mul_comm := by
      rintro ⟨_,u,hu,rfl⟩ ⟨_,w,hw,rfl⟩
      exact Subtype.ext (q_comm (k:=i+2) hu hw (by omega)).eq }
  have exp (t) : v t ^ 2 = 1 := by
    apply Subtype.ext
    change q (i+2) (f t) ^ 2 = 1
    rw [← map_pow, q_kill]
    exact down (sq_shift e i (s.mem t)) (by omega)
  apply comm_card_bound v exp
  apply eq_top_iff.mpr
  rintro ⟨_,u,hu,rfl⟩ _
  obtain ⟨a,ha,b,hb,he⟩ := mem_sup_of_normal_right.mp (s.cover hu)
  have inside : (closure (Set.range f)).map (q (i+2)) ≤
      (closure (Set.range v)).map K.subtype := by
    rw [MonoidHom.map_closure,closure_le]
    rintro _ ⟨_, ⟨t,rfl⟩,rfl⟩
    exact ⟨v t,subset_closure (Set.mem_range_self t),rfl⟩
  obtain ⟨z,hz,hval⟩ := inside (mem_map_of_mem (q (i+2)) ha)
  have eq : z = (⟨q (i+2) u,mem_map_of_mem _ hu⟩ : K) := by
    apply Subtype.ext
    change K.subtype z = q (i+2) u
    rw [hval, ← he, map_mul, q_kill.mpr hb,mul_one]
  exact eq ▸ hz
end Burnside

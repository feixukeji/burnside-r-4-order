import Burnside.Free

/-! Finiteness by square-root adjunction, formalized without a class bound.
The number of possible initial coefficients grows at least linearly along a
shortest alternating word. -/

namespace Burnside
open Subgroup
variable {G : Type*} [Group G]

private def ball (H : Subgroup G) (t : G) : ℕ → Set G
  | 0 => H
  | n+1 => {y | y ∈ H ∨ ∃ a : H, ∃ z ∈ ball H t n, y = a.val * t * z}

private theorem ball_finite (H : Subgroup G) [Finite H] (t : G) (n : ℕ) :
    (ball H t n).Finite := by
  have base : (H : Set G).Finite := Set.finite_coe_iff.mp (by infer_instance)
  induction n with
  | zero => exact base
  | succ n ih =>
    have f := Set.Finite.image2 (fun a : H => fun z : G => a.val * t * z)
      Set.finite_univ ih
    apply (base.union f).subset
    rintro y (h | ⟨a,z,hz,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, Set.mem_univ a, z, hz, rfl⟩

private theorem ball_left (H : Subgroup G) (t : G) (n : ℕ) {a z : G}
    (ha : a ∈ H) (hz : z ∈ ball H t n) : a*z ∈ ball H t n := by
  cases n with
  | zero => exact H.mul_mem ha hz
  | succ n =>
    rcases hz with h | ⟨b,u,hu,rfl⟩
    · exact Or.inl (H.mul_mem ha h)
    · exact Or.inr ⟨⟨a*b, H.mul_mem ha b.property⟩,u,hu,by simp [mul_assoc]⟩

private theorem ball_inc (H : Subgroup G) (t : G) (n : ℕ) :
    ball H t n ⊆ ball H t (n+1) := by
  induction n with
  | zero => exact fun _ h => Or.inl h
  | succ n ih =>
    rintro y (h | ⟨b,u,hu,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b,u,ih hu,rfl⟩

private theorem h_inside (H : Subgroup G) (t : G) (n : ℕ) {a : G}
    (ha : a ∈ H) : a ∈ ball H t n := by
  cases n
  · exact ha
  · exact Or.inl ha

theorem inv_cube (h : ExpFour G) (x : G) : x⁻¹ = x ^ 3 := by
  apply inv_eq_of_mul_eq_one_right
  simpa [pow_succ, mul_assoc] using h x

private theorem rewrite_sep (lawG : ExpFour G) (t b : G) :
    t * b * t = b⁻¹ * t * (t ^ 2 * b⁻¹ * t ^ 2) * t * b⁻¹ := by
  calc
    _ = (b * t * b * t * b)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      simpa [pow_succ, mul_assoc] using lawG (t*b)
    _ = _ := by
      simp only [mul_inv_rev]
      rw [inv_cube lawG t]
      group

private theorem many_heads (lawG : ExpFour G) (H : Subgroup G) (t : G)
    (ht : t^2 ∈ H) (n : ℕ) {y : G}
    (hy : y ∈ ball H t (n+1)) (hs : y ∉ ball H t n) :
    ∃ f : Fin (n+1) → H, Function.Injective f ∧
      ∀ i, ∃ z ∈ ball H t n, y = (f i).val * t * z := by
  induction n generalizing y with
  | zero =>
    rcases hy with ha | ⟨a,z,hz,rfl⟩
    · exact (hs ha).elim
    · exact ⟨fun _ => a, fun i j _ => by omega, fun _ => ⟨z,hz,rfl⟩⟩
  | succ n ih =>
    rcases hy with ha | ⟨a,z,hz,rfl⟩
    · exact (hs (h_inside H t _ ha)).elim
    have hshort : z ∉ ball H t n :=
      fun h => hs (Or.inr ⟨a,z,h,rfl⟩)
    obtain ⟨f,inj,front⟩ := ih hz hshort
    have avoid (i) : f i ≠ 1 := by
      intro he
      obtain ⟨u,hu,hzu⟩ := front i
      rw [he] at hzu
      apply hs
      have h' := ball_left H t n (H.mul_mem a.property ht) hu
      rw [hzu]
      simpa [pow_two, mul_assoc] using ball_inc H t n h'
    let g : Fin (n+1+1) → H := Fin.cases a (fun i => a * (f i)⁻¹)
    refine ⟨g, ?_, ?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun _ => rfl
      · intro h
        simp [g, avoid] at h
      · intro h
        simp [g, avoid] at h
      · intro h
        simp only [g, Fin.cases_succ, mul_right_inj, inv_inj] at h
        exact congrArg Fin.succ (inj h)
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨z,hz,by simp [g]⟩
      | succ i =>
        obtain ⟨u,hu,hzu⟩ := front i
        let b : H := f i
        let v : H := ⟨t^2*b.val⁻¹*t^2,H.mul_mem (H.mul_mem ht (H.inv_mem b.property)) ht⟩
        refine ⟨v.val*t*(b.val⁻¹*u), Or.inr ⟨v,_,ball_left H t _ (H.inv_mem b.property) hu,rfl⟩,?_⟩
        rw [hzu]
        change a.val*t*(b.val*t*u) = _
        rw [show a.val*t*(b.val*t*u) = a.val*(t*b.val*t)*u by group, rewrite_sep lawG]
        simp [g,v,b,mul_assoc]

theorem adjoin_root_finite (lawG : ExpFour G) (H : Subgroup G) [Finite H]
    (t : G) (ht : t^2 ∈ H) : Finite (closure (insert t (H : Set G))) := by
  let n := Nat.card H
  have stable : ball H t (n+1) ⊆ ball H t n := by
    intro y hy
    by_contra hs
    obtain ⟨f,hf,_⟩ := many_heads lawG H t ht n hy hs
    have h := Nat.card_le_card_of_injective f hf
    rw [Nat.card_fin] at h
    exact Nat.not_succ_le_self n h
  let P (g : G) := ∀ u ∈ ball H t n, g*u ∈ ball H t n
  have pmul (a b : G) (ha : P a) (hb : P b) : P (a*b) := by
    intro u hu
    rw [mul_assoc]
    exact ha _ (hb _ hu)
  have act (y : G) (hy : y ∈ closure (insert t (H : Set G))) : P y := by
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | h
      · exact fun u hu => stable (Or.inr ⟨1,u,hu,by simp⟩)
      · exact fun u hu => ball_left H t _ h hu
    | one => exact fun u hu => by simpa
    | mul a b _ _ ha hb => exact pmul a b ha hb
    | inv a _ ha =>
      rw [inv_cube lawG, show a^3 = a*a*a by simp [pow_succ]]
      exact pmul _ _ (pmul _ _ ha ha) ha
  apply Set.finite_coe_iff.mpr
  apply (ball_finite H t n).subset
  intro y hy
  simpa using act y hy 1 (h_inside H t n H.one_mem)

theorem finite_closure (lawG : ExpFour G) (s : Set G) (hs : s.Finite) :
    Finite (closure s) := by
  induction s,hs using Set.Finite.induction_on with
  | empty => simp only [closure_empty]; infer_instance
  | @insert a s _ _ ih =>
    let H := closure s
    let K := closure (insert (a^2) (H : Set G))
    haveI : Finite K := adjoin_root_finite lawG H (a^2)
      (by rw [← pow_mul, show 2*2=4 by decide, lawG]; exact H.one_mem)
    have hK : a^2 ∈ K := subset_closure (Set.mem_insert _ _)
    let L := closure (insert a (K : Set G))
    haveI : Finite L := adjoin_root_finite lawG K a hK
    have hsub : closure (insert a s) ≤ L := by
      apply (closure_le _).mpr
      rintro y (rfl | h)
      · exact subset_closure (Set.mem_insert _ _)
      · have hH : y ∈ H := subset_closure h
        have hy : y ∈ K := subset_closure (Set.mem_insert_of_mem _ hH)
        exact subset_closure (Set.mem_insert_of_mem _ hy)
    exact Finite.of_injective (Subgroup.inclusion hsub) (Subgroup.inclusion_injective hsub)

instance finiteB (d : ℕ) : Finite (B d) := by
  have h := finite_closure (law d) _ (Set.finite_range (x (d:=d)))
  rw [generated] at h
  exact Finite.of_equiv _ (Subgroup.topEquiv (G := B d)).toEquiv

instance nilpotentB (d : ℕ) : Group.IsNilpotent (B d) := (twoGroup d).isNilpotent
end Burnside


import MarkKernel

/-! The universal marked group, imposing elementary abelian normal
closures by killing the squares of each individual normal closure.
This is the mark quotient from Section 3. -/
namespace Br4.Marks
open Burnside Subgroup Finset
variable {r : ℕ}

abbrev normalGen (i : Fin r) := normalClosure ({x i} : Set (B r))
def rels (r : ℕ) : Set (B r) :=
  {z | ∃ i : Fin r, ∃ u ∈ normalGen i, z = u^2}
abbrev radical (r : ℕ) := normalClosure (rels r)
abbrev M (r : ℕ) := B r ⧸ radical r
abbrev mark (r : ℕ) : B r →* M r := QuotientGroup.mk' (radical r)

lemma square_rel (i : Fin r) {u : B r} (h : u ∈ normalGen i) : u^2 ∈ radical r :=
  subset_normalClosure ⟨i,u,h,rfl⟩

lemma near_letter (i : Fin r) : normalGen i ≤ block 0 {i} := by
  apply normalClosure_le_normal
  rintro g (rfl : g = x i)
  exact subset_closure ⟨{i},Finset.Subset.refl _,gen i,by rw [card_singleton];exact mem_top _⟩

abbrev hi (r : ℕ) := QuotientGroup.mk' (high r)

lemma basis_pair (i : Fin r) {u v : B r} (a : u ∈ basis 0 {i}) (b : v ∈ basis 0 {i}) :
    Commute (hi r u) (hi r v) := by
  obtain ⟨S,s,hu,mu⟩ := a
  obtain ⟨T,t,hv,mv⟩ := b
  have sa : i ∈ S := s (mem_singleton_self _)
  have tb : i ∈ T := t (mem_singleton_self _)
  have x := one_le_card.mpr (show S.Nonempty from ⟨_,sa⟩)
  have y := one_le_card.mpr (show T.Nonempty from ⟨_,tb⟩)
  have z := one_le_card.mpr (show (S ∩ T).Nonempty from ⟨i,mem_inter.mpr ⟨sa,tb⟩⟩)
  have e := card_union_add_card_inter S T
  rw [←br_one,←br_map,←MonoidHom.mem_ker,QuotientGroup.ker_mk']
  refine subset_closure ⟨S ∪ T,empty_subset _,hu.br hv,?_⟩
  exact D_anti _ (by omega : (S ∪ T).card+1-1 ≤ S.card+0-1+(T.card+0-1)+1)
    (D_br (law r) mu mv)

lemma block_comm (i : Fin r) {u v : B r} (a : u ∈ block 0 {i}) (b : v ∈ block 0 {i}) :
    Commute (hi r u) (hi r v) := by
  induction a using Subgroup.closure_induction with
  | mem x hx =>
    induction b using Subgroup.closure_induction with
    | mem y hy => exact basis_pair _ hx hy
    | one => simp
    | mul y z _ _ p q => rw [map_mul];exact p.mul_right q
    | inv y _ p => rw [map_inv];exact p.inv_right
  | one => simp
  | mul x y _ _ p q => rw [map_mul];exact p.mul_left q
  | inv x _ p => rw [map_inv];exact p.inv_left

lemma block_sq (i : Fin r) {u : B r} (a : u ∈ block 0 {i}) : hi r u ^ 2 = 1 := by
  induction a using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨S,s,h,m⟩ := hx
    rw [←map_pow,←MonoidHom.mem_ker,QuotientGroup.ker_mk']
    refine subset_closure ⟨S,empty_subset _,h.sq,?_⟩
    exact D_anti _ (by omega : S.card+1-1 ≤ S.card+0-1+1) (D_square (law r) m)
  | one => simp
  | mul x y hx hy p t => rw [map_mul,(block_comm i hx hy).mul_pow,p,t,one_mul]
  | inv x _ p => rw [map_inv,inv_pow,p,inv_one]

theorem radical_le (r : ℕ) : radical r ≤ high r := by
  apply normalClosure_le_normal
  rintro _ ⟨i,u,h,rfl⟩
  exact (QuotientGroup.eq_one_iff _).mp
    ((map_pow (hi r) u 2).trans (block_sq i (near_letter i h)))

lemma mark_square (i : Fin r) {u : B r} (hu : u ∈ normalGen i) :
    mark r u ^ 2 = 1 := by
  rw [←map_pow,←MonoidHom.mem_ker,QuotientGroup.ker_mk']
  exact square_rel i hu

lemma commute_of_squares {A : Type*} [Group A] {a b : A}
    (ha : a^2 = 1) (hb : b^2 = 1) (hab : (a*b)^2 = 1) : Commute a b := by
  rw [pow_two] at ha hb hab
  have h := inv_eq_of_mul_eq_one_left hab
  rw [mul_inv_rev,inv_eq_of_mul_eq_one_left ha,inv_eq_of_mul_eq_one_left hb] at h
  exact h.symm

theorem marked (i : Fin r) {u : M r}
    (h : u ∈ normalClosure ({mark r (x i)} : Set (M r))) : u^2 = 1 := by
  haveI : ((normalGen i).map (mark r)).Normal :=
    Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
  have sub : normalClosure ({mark r (x i)} : Set (M r)) ≤ (normalGen i).map (mark r) := by
    apply normalClosure_le_normal
    rintro _ (rfl : _ = mark r (x i))
    exact mem_map_of_mem _ (subset_normalClosure (Set.mem_singleton _))
  obtain ⟨z,hz,rfl⟩ := sub h
  exact mark_square i hz

theorem universal {A : Type*} [Group A] (e : ExpFour A) (f : Fin r → A)
    (h : ∀ i, ∀ u ∈ normalClosure ({f i} : Set A), u ^ 2 = 1) :
    ∃ g : M r →* A, ∀ i, g (mark r (x i)) = f i := by
  have sub : radical r ≤ (lift e f).ker := by
    apply normalClosure_le_normal
    rintro _ ⟨i,u,hu,rfl⟩
    have t : normalGen i ≤ (normalClosure ({f i} : Set A)).comap (lift e f) := by
      apply normalClosure_le_normal
      rintro _ (rfl : _ = x i)
      rw [SetLike.mem_coe,mem_comap,lift_x]
      exact subset_normalClosure (Set.mem_singleton _)
    rw [SetLike.mem_coe,MonoidHom.mem_ker,map_pow]
    exact h i _ (t hu)
  exact ⟨QuotientGroup.lift _ _ sub,fun i => lift_x e f i⟩

end Br4.Marks

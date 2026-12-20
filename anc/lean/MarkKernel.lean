import Filtration

/-! The full-support part of the subgroup of terms above support degree
starts at weight r+1. The argument works in B(r,4) itself and does not
use a group order formula. Degrees use the series D of Filtration.lean. -/
namespace Br4.Marks
open Burnside Subgroup Finset
variable {r k : ℕ} {S T U : Finset (Fin r)} {u v : B r}

def Exact (S : Finset (Fin r)) (u : B r) :=
  ∀ i : Fin r, Br4.erase r i.val u = if i ∈ S then 1 else u

lemma gen (i : Fin r) : Exact {i} (x i) := by
  intro j
  simp [Br4.erase,Fin.ext_iff,eq_comm]

lemma Exact.br (hu : Exact S u) (hv : Exact T v) : Exact (S ∪ T) (bracket u v) := by
  intro i
  simp only [br_map,hu i,hv i,mem_union]
  by_cases a : i ∈ S <;> by_cases b : i ∈ T <;> simp [a,b,bracket]

lemma Exact.sq (hu : Exact S u) : Exact S (u^2) := by
  intro i; rw [map_pow,hu i]; split <;> simp

def basis (k : ℕ) (U : Finset (Fin r)) : Set (B r) :=
  {z | ∃ S : Finset (Fin r), U ⊆ S ∧ Exact S z ∧ z ∈ D (B r) (S.card+k-1)}

def block (k : ℕ) (U : Finset (Fin r)) := closure (basis k U)

lemma block_anti (h : U ⊆ T) : block k T ≤ block k U := by
  apply Subgroup.closure_mono
  rintro z ⟨S,sub,hz,m⟩
  exact ⟨S,h.trans sub,hz,m⟩

lemma bracket_gen (hu : u ∈ basis k U) (j : Fin r) : bracket u (x j) ∈ basis k U := by
  obtain ⟨S,sub,h,m⟩ := hu
  refine ⟨S ∪ {j},sub.trans subset_union_left,h.br (gen j),?_⟩
  have le := card_union_le S {j}
  rw [card_singleton] at le
  exact D_anti _ (by omega : (S ∪ {j}).card+k-1 ≤ S.card+k-1+0+1)
    (D_br (law r) m (show x j ∈ D (B r) 0 from mem_top _))

instance block_normal (k : ℕ) (U : Finset (Fin r)) : (block k U).Normal where
  conj_mem z hz b := by
    let H := block k U
    let p := fun g : B r => ∀ t ∈ H, g⁻¹*t*g ∈ H
    have fix (j : Fin r) : p (x j) := by
      let c := (MulAut.conj (x j)⁻¹).toMonoidHom
      have sub : H ≤ H.comap c := by
        apply (closure_le _).mpr
        intro t ht
        have u : c t = t * bracket t (x j) := by
          simp only [c,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv,bracket]
          group
        change c t ∈ H
        rw [u]
        exact H.mul_mem (subset_closure ht) (subset_closure (bracket_gen ht j))
      intro t ht
      simpa only [mem_comap,c,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv] using sub ht
    have all (g : B r) : p g := by
      apply generate_positive (law r) p (s:=Set.range (x (d:=r))) _ _ _ (by rw [generated];exact mem_top _)
      · rintro _ ⟨j,rfl⟩;exact fix j
      · intro t ht;simpa using ht
      · intro a b _ _ ha hb t ht
        simpa only [mul_inv_rev,mul_assoc] using hb _ (ha t ht)
    simpa using all b⁻¹ z hz

lemma force (hu : u ∈ block k U) (i : Fin r) (e : Br4.erase r i.val u = 1) :
    u ∈ block k (insert i U) := by
  let H := block k (insert i U)
  let f := QuotientGroup.mk' H
  have sub : block k U ≤ f.eqLocus (f.comp (Br4.erase r i.val)) := by
    apply (closure_le _).mpr
    rintro g ⟨S,s,h,m⟩
    change f g = f (Br4.erase r i.val g)
    rw [h]
    split
    · rename_i hi
      rw [map_one,←MonoidHom.mem_ker,QuotientGroup.ker_mk']
      exact subset_closure ⟨S,insert_subset hi s,h,m⟩
    · rfl
  have eq : f u = f (Br4.erase r i.val u) := sub hu
  rw [e,map_one,←MonoidHom.mem_ker,QuotientGroup.ker_mk'] at eq
  exact eq

lemma all_support (h : u ∈ joint r) (b : u ∈ block k ∅) (T : Finset (Fin r)) :
    u ∈ block k T := by
  induction T using Finset.induction_on with
  | empty => exact b
  | insert i T _ ih => exact force ih i (h i.val i.isLt)

abbrev high (r : ℕ) := block 1 (∅ : Finset (Fin r))

theorem intersection (hr : 2 ≤ r) : joint r ⊓ high r ≤ L (B r) r := by
  intro z hz
  have e : block 1 (univ : Finset (Fin r)) ≤ D (B r) r := by
    apply (closure_le _).mpr
    rintro t ⟨S,s,_,m⟩
    have eq : S = univ := Finset.Subset.antisymm (subset_univ _) s
    subst S
    simpa only [card_univ,Fintype.card_fin,Nat.add_sub_cancel] using m
  have h := e (all_support hz.1 hz.2 univ)
  obtain ⟨m,rfl⟩ : ∃ m, r = m+2 := ⟨r-2,by omega⟩
  exact h

end Br4.Marks

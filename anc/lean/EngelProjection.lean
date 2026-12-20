import CentralEndpoint
import EdgeReduction
import JointLayers

/-! Projecting to the joint deletion kernel. This step is necessary
because a spanning list before the projection may use proper supports. -/
namespace Br4.Engel
open Burnside Subgroup Finset
variable {r n : ℕ}
set_option maxHeartbeats 750000

lemma keep_lands (r n : ℕ) (v : layer r n) : keep r n r v ∈ killed r n r := by
  have sub : (⊤ : Subgroup (layer r n)) ≤ (killed r n r).comap (keep r n r) := by
    rw [←generates,closure_le]
    rintro _ ⟨z,rfl⟩
    rw [SetLike.mem_coe,mem_comap,keep_entry]
    split
    · rename_i h
      rw [kernel_eq_span]
      exact Subgroup.subset_closure ⟨z,h,rfl⟩
    · exact one_mem _
  exact sub (mem_top _)

lemma mark_erase (v : layer 5 4) (hv : Marks.toMarked 5 v.val = 1)
    (i : Fin 5) : Marks.toMarked 5 (induce 4 (Br4.erase 5 i.val) v).val = 1 := by
  obtain ⟨g,hg⟩ := Marks.deletion i
  have eq : m5.comp (Br4.erase 5 i.val) = g.comp m5 := by
    apply PresentedGroup.ext
    intro j
    change m5 (Br4.erase 5 i.val (x j)) = g (Marks.b 5 j)
    rw [hg,Br4.erase,subst_x,apply_ite m5,map_one]
    simp only [Marks.b,Fin.ext_iff,m5]
  obtain ⟨_,z,hz,rfl⟩ := v
  change m5 z = 1 at hv
  change m5 (Br4.erase 5 i.val z) = 1
  exact (DFunLike.congr_fun eq z).trans (by rw [MonoidHom.comp_apply,hv,map_one])

lemma keep_mark (v : layer 5 4) (hv : Marks.toMarked 5 v.val = 1) :
    keep 5 4 5 v = 1 := by
  have step (k : ℕ) (hk : k ≤ 5) : Marks.toMarked 5 (keep 5 4 k v).val = 1 := by
    induction k with
    | zero => exact hv
    | succ k ih =>
      have h := ih (by omega)
      have e := mark_erase _ h ⟨k,hk⟩
      rw [keep,MonoidHom.comp_apply]
      change Marks.toMarked 5 ((keep 5 4 k v).val *
        (induce 4 (Br4.erase 5 k) (keep 5 4 k v)).val⁻¹) = 1
      rw [map_mul,map_inv,h,e,inv_one,one_mul]
  let w : Marks.multilinear 5 := ⟨_,keep_lands 5 4 v⟩
  have eq : Marks.evaluate 4 w = Marks.evaluate 4 1 := by
    rw [map_one]
    exact step _ le_rfl
  exact congrArg Subtype.val (Marks.injective _ (by decide) eq)

lemma erased_item (a b c : Fin r) (t : W r) (i : Fin r) :
    Br4.erase r i.val (item a b c t) = if i ∈ b::c::a::t then 1 else item a b c t := by
  have h (j : Fin r) : Br4.erase r i.val (x j) = if j=i then 1 else x j := by
    simp [Br4.erase,Fin.ext_iff]
  have c1 (z : B r) : bracket 1 z = 1 := by simp [bracket]
  have c2 (z : B r) : bracket z 1 = 1 := by simp [bracket]
  by_cases hit : i=b ∨ i=c ∨ i=a
  · have z : Br4.erase r i.val (basic a b c) = 1 := by
      rcases hit with rfl|rfl|rfl <;>
        simp only [basic,Graded.triple,Marks.term,map_mul,br_map,h,if_true,c1,c2,one_mul]
    have hi : i ∈ b::c::a::t := by
      simp only [List.mem_cons]
      exact hit.imp_right (fun h => h.imp_right Or.inl)
    rw [if_pos hi,item,Marks.act_map,z,Marks.act_one]
  · push Not at hit
    have z : Br4.erase r i.val (basic a b c) = basic a b c := by
      simp only [basic,Graded.triple,Marks.term,map_mul,br_map,h,if_neg hit.1.symm,
        if_neg hit.2.1.symm,if_neg hit.2.2.symm]
    simp only [List.mem_cons,hit.1,hit.2.1,hit.2.2,false_or]
    exact Marks.act_deleted x _ _ _ z h t

lemma project_item (a b c : Fin r) (t : W r) (eq : 3+t.length=n)
    (v : layer r n) (hv : v.val = value n a b c t) (k : ℕ) (hk : k ≤ r) :
    keep r n k v = if ∀ i : Fin r, i.val < k → i ∈ b::c::a::t then v else 1 := by
  induction k with
  | zero => simp [keep]
  | succ k ih =>
    let j : Fin r := ⟨k,hk⟩
    have d : induce n (Br4.erase r k) v = if j ∈ b::c::a::t then 1 else v := by
      have m := item_mem a b c t
      rw [eq] at m
      have e : v = ⟨q (n+1) (item a b c t),mem_map_of_mem _ m⟩ := Subtype.ext hv
      rw [e,induce_mk _ _ _ m]
      apply Subtype.ext
      change q (n+1) (Br4.erase r j.val (item a b c t)) = _
      rw [erased_item]
      split
      · exact map_one _
      · rfl
    rw [keep,MonoidHom.comp_apply,ih (by omega)]
    split
    · rename_i h
      have iff : (∀ i : Fin r, i.val < k+1 → i ∈ b::c::a::t) ↔ j ∈ b::c::a::t := by
        refine ⟨fun p => p j (Nat.lt_succ_self k),?_⟩
        intro e i hi
        by_cases lt : i.val < k
        · exact h _ lt
        · have z : i=j := Fin.ext (show i.val=k by omega)
          exact z.symm ▸ e
      rw [if_congr iff rfl rfl]
      change v * (induce n (Br4.erase r k) v)⁻¹ = _
      rw [d]
      split <;> simp
    · rename_i h
      rw [map_one,if_neg (fun p => h (fun i hi => p i (by omega)))]

end Br4.Engel

import FirstRepeated

/-! A block of marks can be used only as many times as it has elements. Track intersections of the elementary abelian normal closures in the marked group. -/
namespace Br4.NextMark
open Burnside Finset
noncomputable section
variable {i s : ℕ}
set_option maxHeartbeats 1100000

open Marks Subgroup
variable {r k : ℕ} {T : Finset (Fin r)} {u v : M r}

def used (T : Finset (Fin r)) (k : ℕ) : Subgroup (M r) :=
  closure {u | ∃ U ⊆ T, k≤U.card ∧ ∀ j∈U, u∈plane j}

instance usageNormal (T : Finset (Fin r)) (k : ℕ) : (used T k).Normal where
  conj_mem a h b := by
    induction h using Subgroup.closure_induction with
    | mem a h =>
      obtain ⟨U,m,n,t⟩ := h
      exact subset_closure ⟨U,m,n,fun j z => Normal.conj_mem inferInstance _ (t _ z) b⟩
    | one => simp
    | mul x y _ _ h g =>
      rw [show b*(x*y)*b⁻¹=(b*x*b⁻¹)*(b*y*b⁻¹) by group]
      exact Subgroup.mul_mem _ h g
    | inv x _ h =>
      rw [show b*x⁻¹*b⁻¹=(b*x*b⁻¹)⁻¹ by group]
      exact Subgroup.inv_mem _ h

lemma usage_zero (T : Finset (Fin r)) (u : M r) : u ∈ used T 0 :=
  subset_closure ⟨∅,empty_subset _,le_rfl,by simp⟩

lemma usage_high (m : u∈used T k) (e : T.card<k) : u=1 := by
  have g : used T k ≤ ⊥ := by
    rw [used,closure_le]
    rintro _ ⟨U,t,n,_⟩
    exact (e.not_ge (n.trans (card_le_card t))).elim
  exact g m

lemma usage_step (m : u∈used T k) {j : Fin r} (h : j∈T) :
    Burnside.bracket u (Marks.b r j) ∈ used T (k+1) := by
  let π := QuotientGroup.mk' (used T (k+1))
  rw [←QuotientGroup.eq_one_iff,←QuotientGroup.mk'_apply,br_map,br_one]
  induction m using Subgroup.closure_induction with
  | mem w m =>
    obtain ⟨U,t,n,a⟩ := m
    rw [←br_one,←br_map,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
    by_cases b : j∈U
    · rw [(br_one _ _).mpr ((elementary j).comm (a j b) (plane_mem j))]
      exact one_mem _
    refine subset_closure ⟨insert j U,insert_subset h t,by rw [card_insert_of_notMem b];omega,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|r
    · exact bracket_right _ (plane_mem _)
    exact bracket_left (a _ r) _
  | one => simp
  | mul _ _ _ _ m n => rw [map_mul];exact m.mul_left n
  | inv _ _ m => rw [map_inv];exact m.inv_left

lemma usage_product (m : u∈used T k) (l : List (Fin r)) (h : ∀ j∈l, j∈T) :
    Burnside.bracket u (l.map (Marks.b r)).prod ∈ used T (k+1) := by
  induction l with
  | nil => simp [Burnside.bracket]
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,br_right]
    have v := usage_step m (h a List.mem_cons_self)
    have w := ih (fun i k => h i (List.mem_cons_of_mem _ k))
    exact Subgroup.mul_mem _ w (Normal.conj_mem' inferInstance _ v _)

lemma usage_first (l : List (Fin r)) (h : ∀ j∈l, j∈T) :
    (l.map (Marks.b r)).prod ∈ used T 1 := by
  apply Subgroup.list_prod_mem
  intro u m
  obtain ⟨j,k,rfl⟩ := List.mem_map.mp m
  refine subset_closure ⟨{j},singleton_subset_iff.mpr (h _ k),by simp,?_⟩
  intro i g
  rw [mem_singleton.mp g];exact plane_mem _

end
end Br4.NextMark

import JoinKernel

/-! Rank arithmetic for representative spaces. All dimensions are
taken in ambient list spaces. Computations with relative quotients
use the kernel of the quotient map restricted to a subspace. -/
namespace Br4.LV
open Submodule Module
noncomputable section
variable {I D E : Type} [DecidableEq I] {l : List I} [AddCommGroup D] [Module F D]
  [AddCommGroup E] [Module F E]
set_option maxHeartbeats 900000

lemma add_one_dim (A : Submodule F D) [Module.Finite F A] {v : D} (ne : v ∉ A) :
    finrank F ↥(A ⊔ span F {v}) = finrank F A + 1 := by
  have d : Disjoint A (span F {v}) := disjoint_span_singleton.mpr (fun h => (ne h).elim)
  have e := finrank_sup_add_finrank_inf_eq A (span F {v})
  rw [d.eq_bot,finrank_bot,add_zero,finrank_span_singleton (show v≠0 by rintro rfl;exact ne (zero_mem _))] at e
  exact e

lemma one_dim_bound (A : Submodule F D) [Module.Finite F A] (v : D) :
    finrank F ↥(A ⊔ span F {v}) ≤ finrank F A + 1 := by
  by_cases n : v ∈ A
  · rw [sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr n))];omega
  exact (add_one_dim A n).le

lemma extend_rank (A : Submodule F E) [Module.Finite F A] (W U : Submodule F D)
    [Module.Finite F W] (f : D →ₗ[F] E) (h : U ≤ W) (k : U ≤ A.comap f) :
    finrank F ↥(A ⊔ W.map f) ≤ finrank F A + (finrank F W - finrank F U) := by
  have a := finrank_sup_add_finrank_inf_eq A (W.map f)
  have b := rank_null (W.map f) A.mkQ
  rw [ker_mkQ,inf_comm,←Submodule.map_comp] at b
  have t := rank_null W (A.mkQ.comp f)
  haveI := finiteDimensional_of_le (show W ⊓ LinearMap.ker (A.mkQ.comp f) ≤ W from inf_le_left)
  have g : U ≤ W ⊓ LinearMap.ker (A.mkQ.comp f) := by
    refine le_inf h ?_
    intro v m
    rw [LinearMap.mem_ker,LinearMap.comp_apply,mkQ_apply,Quotient.mk_eq_zero]
    exact k m
  have e := finrank_mono g
  omega

lemma represented (A : Submodule F E) [Module.Finite F A] (B : Submodule F E)
    (C : Submodule F D) [Module.Finite F C] (U : Submodule F D) (f : D →ₗ[F] E)
    (g : B ≤ A ⊔ C.map f) (h : U ≤ C) (k : U ≤ A.comap f) :
    finrank F B ≤ finrank F A + (finrank F C-finrank F U) :=
  (finrank_mono g).trans (extend_rank A C U f h k)

def dim (l : List I) := finrank F (words l) - finrank F (rel l)
def dimPlus (l : List I) := finrank F (words l) - finrank F (plus l)

lemma dim_def (l : List I) : finrank F (words l)=finrank F (rel l)+dim l := by
  have k := finrank_mono (rel_words l);unfold dim;omega

omit [DecidableEq I] in
lemma rank_sub (l : List I) : finrank F (words l)-finrank F (Q l)=imageRank l := by
  rw [←split_rank];omega

lemma defect_case (n : ℕ) : defect n=0 ∨ defect n=1 := by
  unfold defect;split <;> simp

theorem kernel_dimension (nd : l.Nodup) (big : 1 ≤ l.length) :
    finrank F (Q l) = finrank F (rel l) + defect (l.length+1) := by
  by_cases tiny : l.length ≤ 3
  · rw [small_Q nd big tiny,defect,if_neg (by omega),add_zero]
  have h : 4≤l.length := by omega
  rcases defect_case (l.length+1) with e|e
  · rw [Q_trivial nd h e,e,add_zero]
  obtain ⟨v,m⟩ := exists_special nd h
  rw [Q_bound nd h m,add_one_dim _ (m.nonzero nd h e),e]

theorem diagonal_add (nd : l.Nodup) (big : 1 ≤ l.length) :
    dim l = imageRank l + defect (l.length+1) := by
  have h := split_rank l
  rw [kernel_dimension nd big] at h
  unfold dim;omega

lemma dim_perm {s : List I} (p : s.Perm l) : dim s=dim l := by
  rw [dim,dim,words_perm p,rel_perm p]

omit [DecidableEq I] in
lemma image_perm {s : List I} (p : s.Perm l) : imageRank s=imageRank l := by
  rw [←rank_sub,←rank_sub,words_perm p,Q_perm p]

end
end Br4.LV

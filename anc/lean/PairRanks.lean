import InvisibleSwap

/-! Bounds in the pair filtration S ≤ J ≤ K. Each added summand
is the dimension of a space of representatives after previously
established relations have been factored out. -/
namespace Br4.LV
open Submodule Module
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {o l : List I} {v : V I}
set_option maxHeartbeats 1200000

def baseF (x y : I) (l : List I) := rel l ⊔ splitSpace x y l

omit [DecidableEq I] in
lemma adj_sub (x y : I) (l : List I) : adj x y l ≤ words l :=
  adj_le (fun _ _ p => atom p)

lemma Pair.finiteF (p : Pair x y l) : Module.Finite F (baseF x y l) :=
  finiteDimensional_of_le (show baseF x y l ≤ words l from
    sup_le (rel_words _) ((split_S _ _ _).trans p.S_sub))
lemma Pair.finiteS (p : Pair x y l) : Module.Finite F (baseS x y l) :=
  finiteDimensional_of_le (show baseS x y l ≤ words l from sup_le (rel_words _) p.S_sub)
lemma Pair.finiteJ (p : Pair x y l) : Module.Finite F (floorJ x y l) :=
  finiteDimensional_of_le (show floorJ x y l ≤ words l from sup_le (rel_words _) p.J_sub)
lemma Pair.finiteK (p : Pair x y l) : Module.Finite F ↥(rel l ⊔ K x y l) :=
  finiteDimensional_of_le (show rel l ⊔ K x y l ≤ words l from sup_le (rel_words _) p.K_sub)

lemma TwoNew.range_front (h : TwoNew x y o) :
    (words (x::o)).map (phi x y) = splitSpace x y (x::y::o) := by
  rw [h.insert.phi_range,splitSpace,adj_perm x y (List.Perm.swap _ _ _)]
  rfl

lemma TwoNew.rank_F (h : TwoNew x y o) :
    finrank F (baseF x y (x::y::o)) ≤ finrank F (rel (x::y::o))+imageRank (x::o) := by
  rw [baseF,←h.range_front,←rank_sub]
  apply extend_rank _ _ _ _ (Q_sub _)
  intro v m
  exact (rel_perm (List.Perm.swap _ _ _)).le (split_vanish h.insert m)

lemma TwoNew.rank_S (h : TwoNew x y o) (big : 2≤o.length) :
    finrank F (baseS x y (x::y::o)) ≤ finrank F (rel (x::y::o))+imageRank (x::o)+
      (if (o.length+2)%4=3 then 0 else 1) := by
  let l := x::y::o
  let A := baseF x y l
  let e := diff x y (wt (x::o++[y]))
  haveI := h.pair.finiteF
  have bound : ∀ v ∈ words l, diff x y v + ends x y v • e ∈ A := by
    intro v m
    exact (sup_le_sup_right (plus_rel _) _) (h.pair.delta (by simp;omega) (.refl _) m)
  split
  · rename_i k
    obtain ⟨v,hv,p,g⟩ := h.corner (by omega) k
    have a := bound v hv
    rw [p,one_smul] at a
    have m : e ∈ A := (Submodule.add_mem_iff_right _ (mem_sup_left g)).mp a
    have sub : baseS x y l ≤ A := by
      refine sup_le le_sup_left ?_
      rintro _ ⟨u,hu,rfl⟩
      exact (Submodule.add_mem_iff_left _ (A.smul_mem (ends x y u) m)).mp (bound u hu)
    rw [Nat.add_zero]
    exact (finrank_mono sub).trans h.rank_F
  · have sub : baseS x y l ≤ A ⊔ span F {e} := by
      refine sup_le (le_trans le_sup_left le_sup_left) ?_
      rintro _ ⟨v,hv,rfl⟩
      exact (aff_eq le_sup_left (bound v hv)).mpr (mem_sup_right
        (Submodule.smul_mem _ _ (subset_span (Set.mem_singleton e))))
    exact (finrank_mono sub).trans ((one_dim_bound A e).trans (Nat.add_le_add_right h.rank_F 1))

lemma TwoNew.rank_J (h : TwoNew x y o) (big : 2≤o.length) :
    finrank F (floorJ x y (x::y::o)) ≤ finrank F (baseS x y (x::y::o)) +
      (if (o.length+2)%4=0 then imageRank (x::o) else dim (x::o)) := by
  haveI := h.pair.finiteS
  have e : floorJ x y (x::y::o) = baseS x y (x::y::o) ⊔ (words (x::o)).map (j x y) := by
    rw [floorJ,baseS,h.insert.j_range,adj_perm x y (List.Perm.swap _ _ _),sup_assoc]
    rfl
  rw [e]
  split
  · rename_i k
    rw [←rank_sub]
    apply extend_rank _ _ _ _ (Q_sub _)
    intro v m
    by_cases sm : o.length=2
    · rw [small_Q h.insert.nd (by simp) (by simp [sm])] at m;exact h.map_bS m
    exact h.mod_zero (by omega) (by omega) m
  · exact extend_rank _ _ _ _ (rel_words _) (fun _ m => h.map_bS m)

lemma TwoNew.rank_K (h : TwoNew x y o) (ne : o≠[]) :
    finrank F ↥(rel (x::y::o) ⊔ K x y (x::y::o)) ≤ finrank F (floorJ x y (x::y::o))+imageRank o := by
  haveI := h.pair.finiteJ
  rw [←separated_image h ne,sup_comm,←rank_sub]
  exact extend_rank _ _ _ _ (Q_sub _) (fun _ m => (h.previous
    (stable h.nd (List.length_pos_iff.mpr ne))).insertion h m)

lemma TwoNew.rank_all (h : TwoNew x y o) :
    finrank F (words (x::y::o)) ≤ finrank F ↥(rel (x::y::o) ⊔ K x y (x::y::o))+1 := by
  haveI := h.pair.finiteK
  let l := x::y::o
  let e := wt (x::o++[y])
  have sub : words l ≤ (rel l ⊔ K x y l) ⊔ span F {e} := by
    intro v m
    have d := h.pair.end_decomp (.refl _) m
    exact (aff_eq (le_trans (sup_le_sup_right (plus_rel l) _) le_sup_left) d).mpr
      (mem_sup_right (Submodule.smul_mem _ _ (subset_span (Set.mem_singleton e))))
  exact (finrank_mono sub).trans (one_dim_bound _ _)

end
end Br4.LV

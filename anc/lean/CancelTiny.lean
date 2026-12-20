import CancelShort

/-! The last two small cases use only interchange and adjacency. In the two-pair case equivariance of front insertion leaves one generator. -/
namespace Br4.LV
open Submodule Module
noncomputable section
variable {I C : Type} [DecidableEq I] [AddCommGroup C] [Module F C]
variable {x y z a b' : I} {l w s t : List I} {v : V I} {g : V I →ₗ[F] C}
set_option maxHeartbeats 1100000

omit [DecidableEq I] in
lemma one_bound {c : C} (h : ∀ w, w.Perm l → g (wt w)=0 ∨ g (wt w)=c) :
    finrank F ↥((words l).map g) ≤ 1 := by
  have k : (words l).map g ≤ span F {c} := by
    apply map_le_iff_le_comap.mpr
    refine words_le (fun w q => ?_)
    rw [mem_comap]
    rcases h w q with t|t
    · rw [t];exact zero_mem _
    rw [t];exact subset_span (Set.mem_singleton _)
  have b := one_dim_bound (⊥ : Submodule F C) c
  rw [bot_sup_eq,finrank_bot,zero_add] at b
  exact (finrank_mono k).trans b

lemma swap_at (p : Pair x y l) (h : S x y l ≤ LinearMap.ker g) {r : List I}
    (q : (s++x::(t++y::r)).Perm l) :
    g (wt (s++x::(t++y::r))) = g (wt (s++y::(t++x::r))) := by
  have m := LinearMap.mem_ker.mp (h (S_mem _ _ (atom q)))
  rw [diff_wt,tau_layout p q,map_add,LV.add_zero_iff] at m
  exact m

lemma last_two_bound (p : Pair x y [x,y]) (h : S x y [x,y] ≤ LinearMap.ker g) :
    finrank F ↥((words [x,y]).map g) ≤ 1 := by
  apply one_bound (c:=g (wt [x,y]))
  intro w q
  have b := List.mem_permutations'.mpr q
  change w∈[[x,y],[y,x]] at b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at b
  rcases b with rfl|rfl
  · exact .inr rfl
  exact .inr (swap_at p h (s:=[]) (t:=[]) (r:=[]) (.refl _)).symm

lemma Cancel.three (c : Cancel x y [x,y,z] g) :
    finrank F ↥((words [x,y,z]).map g) ≤ 1 := by
  have a : [x,y,z].Perm [x,y,z] := .refl _
  have b : [z,x,y].Perm [x,y,z] := List.perm_append_singleton _ _ |>.symm
  have d : [x,z,y].Perm [x,y,z] := (List.Perm.swap _ _ _).cons _
  have t : g (wt [x,y,z])=0 :=
    LinearMap.mem_ker.mp (c.adj (subset_span ⟨[],[z],a,rfl⟩))
  have u : g (wt [z,x,y])=0 :=
    LinearMap.mem_ker.mp (c.adj (subset_span ⟨[z],[],b,rfl⟩))
  have t' : g (wt [y,x,z])=0 := (swap_at c.pair c.S (s:=[]) (t:=[]) (r:=[z]) a).symm.trans t
  have u' : g (wt [z,y,x])=0 := (swap_at c.pair c.S (s:=[z]) (t:=[]) (r:=[]) b).symm.trans u
  have k : g (wt [y,z,x])=g (wt [x,z,y]) := (swap_at c.pair c.S (s:=[]) (t:=[z]) (r:=[]) d).symm
  apply one_bound (c:=g (wt [x,z,y]))
  intro w q
  have m := List.mem_permutations'.mpr q
  change w∈[[x,y,z],[y,x,z],[y,z,x],[x,z,y],[z,x,y],[z,y,x]] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl t
  · exact .inl t'
  · exact .inr k
  · exact .inr rfl
  · exact .inl u
  exact .inl u'

end
end Br4.LV

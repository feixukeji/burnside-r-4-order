import PathFormula

/-! Partition the permutation columns into fibers of a labeling map.
A bundle is the product over a fiber, with each bijection used once. -/
namespace Br4.Plane
open Subgroup Finset
noncomputable section
variable {I J : Type} [DecidableEq I] [DecidableEq J] {x y : I} {l w r : List I}
  {f : I → J} {v : List J}
set_option maxHeartbeats 1000000

def orders (l : List I) := l.permutations.toFinset
def lifts (l : List I) (f : I → J) (v : List J) := (orders l).filter (fun w => w.map f = v)
def bundle (l : List I) (f : I → J) (v : List J) : Vector l :=
  ∏ w ∈ lifts l f v, column l w

def bundles (l : List I) (f : I → J) : Subgroup (Vector l) :=
  closure {z | ∃ v : List J, v.Perm (l.map f) ∧ z = bundle l f v}

@[simp] lemma order_iff : w ∈ orders l ↔ w.Perm l := by simp [orders]
@[simp] lemma lifts_iff : w ∈ lifts l f v ↔ w.Perm l ∧ w.map f = v := by simp [lifts]
lemma in_bundle (h : v.Perm (l.map f)) : bundle l f v ∈ bundles l f :=
  Subgroup.subset_closure ⟨v,h,rfl⟩

lemma bundles_le {S : Subgroup (Vector l)}
    (h : ∀ v, v.Perm (l.map f) → bundle l f v ∈ S) : bundles l f ≤ S := by
  rw [bundles,closure_le]
  rintro _ ⟨v,hv,rfl⟩; exact h v hv

lemma bundles_sub (l : List I) (f : I → J) : bundles l f ≤ span l := by
  apply bundles_le
  intro v _
  exact (span l).prod_mem fun _ h => word_of (lifts_iff.mp h).1

instance finite_bundles (l : List I) (f : I → J) : Finite (bundles l f) :=
  finite_sub (bundles_sub l f)

def reindex (q : w.Perm l) : Vector l →* Vector w where
  toFun v d := v ⟨d.val,valid_perm d.property q.symm⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma reindex_bundle (q : w.Perm l) (f : I → J) (v : List J) :
    reindex q (bundle l f v) = bundle w f v := by
  have eq : lifts l f v = lifts w f v := by
    ext z
    rw [lifts_iff,lifts_iff]
    exact and_congr_left' ⟨fun h => h.trans q.symm,fun h => h.trans q⟩
  rw [bundle,bundle,map_prod,eq]
  rfl

lemma reorder_lower (q : w.Perm l) (f : I → J) :
    Nat.card (bundles w f) ≤ Nat.card (bundles l f) := by
  apply compare (f:=reindex q)
  apply bundles_le
  intro v g
  exact ⟨_,in_bundle (g.trans (q.map _)),reindex_bundle q _ _⟩

omit [DecidableEq I] [DecidableEq J] in
lemma map_unique (nd : (l.map f).Nodup) (q : w.Perm l) (p : r.Perm l)
    (e : w.map f = r.map f) : w = r := by
  have inj := List.inj_on_of_nodup_map nd
  apply List.ext_getElem (by rw [q.length_eq,p.length_eq])
  intro i hw hr
  exact inj (q.mem_iff.mp (List.getElem_mem hw)) (p.mem_iff.mp (List.getElem_mem hr))
    (by simpa [List.getElem?_eq_getElem,hw,hr] using congrArg (fun t => t[i]?) e)

lemma distinct_bundle (nd : (l.map f).Nodup) (q : w.Perm l) :
    bundle l f (w.map f) = column l w := by
  have a : lifts l f (w.map f) = {w} := by
    ext r
    rw [lifts_iff,mem_singleton]
    exact ⟨fun h => map_unique nd h.1 q h.2, by rintro rfl;exact ⟨q,rfl⟩⟩
  rw [bundle,a,prod_singleton]

theorem distinct_bundles (nd : (l.map f).Nodup) : bundles l f = span l := by
  refine le_antisymm (bundles_sub l f) (span_le ?_)
  intro w q
  rw [←distinct_bundle nd q]
  exact in_bundle (q.map _)

end
end Br4.Plane

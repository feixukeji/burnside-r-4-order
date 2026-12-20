import EndCoordinates

/-! Two disjoint consecutive insertions commute. A reading invariant
under a pair of exchanges descends through both insertions. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y a b : I} {s t l : List I} {v : V I}
set_option maxHeartbeats 1000000

lemma Remote.expand (g : Remote x y a b) (v : List I) :
    LV.expand x y (LV.expand a b v) = LV.expand a b (LV.expand x y v) := by
  induction v with
  | nil => rfl
  | cons i s ih =>
    by_cases m : i=x
    · subst i
      rw [expand_other _ _ g.xa,expand_cons,expand_cons,expand_other _ _ g.xa,
        expand_other _ _ g.ya,ih]
    by_cases n : i=a
    · subst i
      rw [expand_cons,expand_other _ _ m,expand_other _ _ g.xb.symm,
        expand_other _ _ m,expand_cons,ih]
    rw [expand_other _ _ n,expand_other _ _ m,expand_other _ _ m,expand_other _ _ n,ih]

lemma Remote.jj (g : Remote x y a b) (v : V I) :
    j x y (j a b v) = j a b (j x y v) := by
  have k : (j x y).comp (j a b)=(j a b).comp (j x y) := by
    apply lin_ext;intro w; simp only [LinearMap.comp_apply,j_wt,g.expand]
  exact LinearMap.congr_fun k _

lemma Remote.insert_adj (g : Remote x y a b) (h : Insertion x y l) (m : v ∈ adj a b l) :
    j x y v ∈ adj a b (y::l) := by
  suffices z : adj a b l ≤ (adj a b (y::l)).comap (j x y) from z m
  apply adj_le
  intro s t q
  have p := h.target q
  rw [expand_append,expand_other _ _ g.xa.symm,expand_other _ _ g.xb.symm] at p
  rw [mem_comap,j_wt,expand_append,expand_other _ _ g.xa.symm,expand_other _ _ g.xb.symm]
  exact subset_span ⟨_,_,p,rfl⟩

lemma Remote.insert_split (g : Remote x y a b) (h : Insertion x y l) (m : v ∈ splitSpace a b l) :
    j x y v ∈ splitSpace a b (y::l) := by
  obtain ⟨v,hv,rfl⟩ := m
  rw [←g.join]
  exact mem_map_of_mem (g.insert_adj h hv)

lemma Remote.insert_S (g : Remote x y a b) (h : Insertion x y l) (m : v ∈ S a b l) :
    j x y v ∈ S a b (y::l) := by
  obtain ⟨v,hv,rfl⟩ := m
  rw [←g.join];exact S_mem _ _ (h.j_words hv)

lemma Remote.split_diff (g : Remote x y a b) (u : V I) :
    phi a b (diff x y u) = diff x y (phi a b u) := (g.transpose.split _).symm

end
end Br4.LV

namespace Br4.Triples
open LV Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y a b : I} {s t l : List I} {v : V I} {f : Test I}
set_option maxHeartbeats 850000

lemma Respects.zero (k : Respects f l x y) : S x y l ≤ LinearMap.ker f := by
  rintro _ ⟨v,m,rfl⟩
  rw [LinearMap.mem_ker,diff_eq,map_add,k _ m,two]

lemma Respects.descend (k : Respects f (y::l) x y)
    (h : Insertion x y l) (z : plus (y::l) ≤ LinearMap.ker f) :
    plus l ≤ LinearMap.ker (f.comp (j x y)) := by
  intro v m
  exact (show floorS x y (y::l) ≤ _ from sup_le z k.zero) (h.join_plus m)

lemma Respects.reduce (k : Respects f (y::l) x y)
    (h : Insertion x y l) (z : plus (y::l) ≤ LinearMap.ker f) (m : v ∈ Q (y::l)) :
    ∃ u ∈ Q l, f v=f (j x y u) := by
  obtain ⟨u,p,g⟩ := h.cover m
  exact ⟨u,p,compare_mod g (sup_le z k.zero)⟩

lemma Respects.insert (k : Respects f (y::l) a b)
    (h : Insertion x y l) (g : Remote x y a b) :
    Respects (f.comp (j x y)) l a b := by
  apply respect
  intro v hv
  exact k.zero (g.insert_S h hv)

end
end Br4.Triples

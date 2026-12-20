import CubicProjection

/-! Contextual cubic sums in all arities. We enumerate three nonempty
subsequences with multiplicity and retain exactly the concatenations
which permute the actor list. For distinct actors these are the ordered
three-column allocations of the manuscript. -/
namespace Br4.Marks
open Burnside Subgroup
variable {I : Type*} {r : ℕ}

lemma subs_subset {l w : List I} (h : l ∈ subs w) : l ⊆ w := by
  induction w generalizing l with
  | nil => simp [subs] at h
  | cons i w ih =>
    rw [subs,List.mem_append,List.mem_append,List.mem_singleton,List.mem_map] at h
    rcases h with (e|rfl)|⟨u,hu,rfl⟩
    · exact fun _ hx => List.mem_cons_of_mem _ (ih e hx)
    · simp
    · exact List.cons_subset_cons _ (ih hu)

lemma concat_subset {u v : List (List I)} {w z : List I} (h : z ∈ concat u v)
    (a : ∀ l ∈ u, l ⊆ w) (b : ∀ l ∈ v, l ⊆ w) : z ⊆ w := by
  obtain ⟨s,hs,t⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp t
  intro i hi
  exact (List.mem_append.mp hi).elim (fun e => a s hs e) (fun e => b j hj e)

lemma allocated_subset {z w : List I} (h : z ∈ allocated w) : z ⊆ w :=
  concat_subset h (fun _ t => concat_subset t (fun _ g => subs_subset g)
    (fun _ g => subs_subset g)) (fun _ t => subs_subset t)

def shuffles [DecidableEq I] (w : List I) :=
  (allocated w).filter (fun v => decide (v.Perm w))

lemma shuffle_perm [DecidableEq I] {z w : List I} (h : z ∈ shuffles w) :
    z.Perm w := of_decide_eq_true (List.mem_filter.mp h).2

lemma discard_duplicates (u : M r) {w : List (Fin r)} (hw : w.Nodup)
    (L : List (List (Fin r))) (sub : ∀ v ∈ L, v ⊆ w) :
    combine (b r) u (L.filter fun z => decide (z.Perm w)) =
      combine (b r) u (L.filter fun z => w.all (fun i => z.contains i)) := by
  induction L with
  | nil => rfl
  | cons z t ih =>
    have e := ih (fun v hv => sub v (List.mem_cons_of_mem _ hv))
    unfold combine at e ⊢
    rw [List.filter_cons,List.filter_cons]
    by_cases d : z.Nodup
    · have cond : decide (z.Perm w) = w.all (fun i => z.contains i) := by
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
          List.perm_ext_iff_of_nodup d hw]
        exact ⟨fun q i h => (q i).mpr h,fun q i => ⟨fun h => sub z List.mem_cons_self h,q i⟩⟩
      rw [cond]
      split <;> simp only [List.map_cons,List.prod_cons,e]
    · split_ifs <;> simp only [List.map_cons,List.prod_cons,act_repeat u z d,one_mul,e]

def context {A : Type*} [Group A] (f : Fin r → A) (l : Fin r) (s w t : List (Fin r)) :=
  ((shuffles w).map fun z => act f (f l) (s ++ z ++ t)).prod

lemma marked_cubic (l : Fin r) (s w t : List (Fin r)) (hw : w.Nodup)
    (fresh : ∀ i ∈ w, i ≠ l ∧ i ∉ s) :
    context (b r) l s w t = 1 := by
  let u := act (b r) (b r l) s
  have mem : u ∈ plane l := act_mem (plane_mem l) _ _
  have avail (i : Fin r) (h : i ∈ w) :
      ∃ f : M r →* M r, f u = u ∧ ∀ j, f (b r j) = if j=i then 1 else b r j := by
    obtain ⟨g,e⟩ := deletion i
    have z := fresh i h
    have fix : g (b r l) = b r l := by rw [e,if_neg (Ne.symm z.1)]
    exact ⟨g,(act_deleted _ _ _ _ fix e s).trans (if_neg z.2),e⟩
  have all := allocated_eq (lawM r) (elementary l) mem (b r) w
  have z : combine (b r) u (shuffles w) = 1 :=
    (discard_duplicates u hw _ (fun _ h => allocated_subset h)).trans
      (project_columns l u mem w avail _ all)
  have tail := act_prod (elementary l) (act (b r) u) (fun j => act_mem mem _ j)
    (b r) t (shuffles w)
  unfold combine at z
  rw [z,act_one] at tail
  unfold context
  simp only [act_append]
  exact tail.symm

lemma joint_context (l : Fin r) (s w t : List (Fin r))
    (cover : ∀ i : Fin r, i ∈ l::(s++w++t)) :
    context x l s w t ∈ joint r := by
  intro j hj
  let i : Fin r := ⟨j,hj⟩
  have rule (z : Fin r) : Br4.erase r j (x z) = if z=i then 1 else x z := by
    simp [Br4.erase,i,Fin.ext_iff]
  unfold context
  rw [map_list_prod]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
  rcases List.mem_cons.mp (cover i) with h|h
  · rw [act_map,rule,if_pos h.symm,act_one]
  · have eq := ((shuffle_perm hv).append_left s).append_right t
    have inw := eq.mem_iff.mpr h
    by_cases e : l=i
    · rw [act_map,rule,if_pos e,act_one]
    · rw [act_deleted x _ i _ ((rule l).trans (if_neg e)) rule,if_pos inw]

/-- Proposition 5, validity of every contextual cubic relation in the
full exponent-four variety. Index r denotes gamma_(r+1). -/
theorem cubic_relation (hr : 2 ≤ r) (l : Fin r) (s w t : List (Fin r)) (hw : w.Nodup)
    (fresh : ∀ i ∈ w, i ≠ l ∧ i ∉ s) (cover : ∀ i : Fin r, i ∈ l::(s++w++t)) :
    context x l s w t ∈ L (B r) r := by
  rw [←test_iff hr (joint_context l s w t cover)]
  unfold context
  rw [map_list_prod,List.map_map]
  simp only [Function.comp_def,act_map]
  exact marked_cubic l s w t hw fresh

end Br4.Marks

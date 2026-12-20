import TriplesData
import IncrementSub

/-! Soundness of the six-mark certificates. A reading may have a
nonzero value on the common full cubic. Each relation used has a
genuine mark outside the allocated segment. -/
namespace Br4.Triples
open LV
noncomputable section
variable {I : Type} [DecidableEq I] {l : List I} {b : Tag → List I} {f : Test I}
set_option maxHeartbeats 1000000

def value (b : Tag → List I) (l : List I) (f : Test I) (w : W) :=
  f (select l (mon b w))

structure Local (b : Tag → List I) (l : List I) (f : Test I) : Prop where
  nd : l.Nodup
  mask : ∀ i : Tag, i≠0 → ∃ x, x∈l ∧ b i=[x] ∧ ∀ j, x∈b j → j=i
  vanish : proper l ≤ LinearMap.ker f
  swap12 : ∀ w, value b l f (w.map (Equiv.swap 1 2))=value b l f w
  swap23 : ∀ w, value b l f (w.map (Equiv.swap 2 3))=value b l f w
  swap45 : ∀ w, value b l f (w.map (Equiv.swap 4 5))=value b l f w
  swap56 : ∀ w, value b l f (w.map (Equiv.swap 5 6))=value b l f w

lemma Local.term_zero (h : Local b l f) (p : Cut) (m : permitted p=true) :
    ((terms p).map (value b l f)).sum=0 := by
  obtain ⟨i,k,e⟩ := List.any_eq_true.mp m
  obtain ⟨x,_,eq,_⟩ := h.mask i (of_decide_eq_true e)
  have k' : mon b p.1 ∈ marked x ∨ mon b p.2.2 ∈ marked x :=
    (List.mem_append.mp k).imp (mon_hit b eq) (mon_hit b eq)
  have q := proper_context h.nd k' (op_power (p.2.1.flatMap b))
  rw [←sub_norm] at q
  have z := LinearMap.mem_ker.mp (h.vanish q)
  rw [map_list_sum,map_list_sum,List.map_map,List.map_map] at z
  rw [terms,List.map_map]
  exact z

lemma Local.drop (h : Local b l f) {w : W} (m : marks.any (fun i => decide (w.count i ≠ 1))=true) :
    value b l f w = 0 := by
  obtain ⟨i,hi,e⟩ := List.any_eq_true.mp m
  have good : ∀ j ∈ marks, j≠0 := by decide
  obtain ⟨x,p,eq,g⟩ := h.mask i (good i hi)
  have n := of_decide_eq_true e
  rw [value]
  by_cases off : i ∉ w
  · rw [omit_mark p (mon_avoid b g off),map_zero]
  have k := List.count_pos_iff.mpr (not_not.mp off)
  rw [omit_repeat h.nd (mon_repeat b eq (by omega : 1 < w.count i)),map_zero]

lemma Local.cube (h : Local b l f) {w : W}
    (k : marks.any (fun i => decide (w.count i ≠ 1))≠true)
    (m : [0,0,0] <:+: w) : value b l f w=0 := by
  obtain ⟨s,t,rfl⟩ := m
  have a : (1:Tag) ∈ s++[0,0,0]++t := by
    by_contra no
    exact k (List.any_eq_true.mpr ⟨1,by decide,decide_eq_true (by rw [List.count_eq_zero.mpr no];decide)⟩)
  have v : (1:Tag)∈s ∨ (1:Tag)∈t := by simpa using a
  obtain ⟨x,_,eq,_⟩ := h.mask 1 (by decide)
  have g : mon b s ∈ marked x ∨ mon b t ∈ marked x := v.imp (mon_hit b eq) (mon_hit b eq)
  have z : op (mon b [0,0,0]) = 0 := by
    rw [mon_cons,mon_cons,mon_one,←LV.mul_assoc,op_mul,op_mul,op_cube]
  rw [value,mon_app,mon_app]
  exact h.vanish (proper_context h.nd g z)

lemma gate_value (g : W → F) (i j : Tag) (h : ∀ w, g (w.map (Equiv.swap i j))=g w) (w : W) :
    g (gate i j w) = g w := by rw [gate];split <;> simp [h]

lemma Local.reduced (h : Local b l f) (v : Row) :
    ((v.filterMap reduce).map (value b l f)).sum = (v.map (value b l f)).sum := by
  induction v with
  | nil => rfl
  | cons w v ih =>
    by_cases a : marks.any (fun i => decide (w.count i ≠ 1))=true
    · rw [List.filterMap_cons,show reduce w=none by rw [reduce,if_pos a]]
      simpa [h.drop a] using ih
    by_cases d : [0,0,0] <:+: w
    · rw [List.filterMap_cons,show reduce w=none by rw [reduce,if_neg a,if_pos d]]
      simpa [h.cube a d] using ih
    have z : value b l f (normalize w) = value b l f w := by
      rw [normalize,gate_value _ _ _ h.swap45,gate_value _ _ _ h.swap56,gate_value _ _ _ h.swap45,
        gate_value _ _ _ h.swap12,gate_value _ _ _ h.swap23,gate_value _ _ _ h.swap12]
    rw [List.filterMap_cons,show reduce w=some (normalize w) by rw [reduce,if_neg a,if_neg d]]
    simp [z,ih]

lemma pairs_zero (g : W → F) (v : Row) (ok : pairs v=true) : (v.map g).sum=0 := by
  induction v using pairs.induct with
  | case1 => rfl
  | case2 => contradiction
  | case3 a t ih =>
    rw [pairs,if_pos rfl] at ok
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih ok,add_zero,LV.two]
  | case4 a b t ne => simp [pairs,ne] at ok

theorem Local.sound (h : Local b l f) {c : List Cut} {v : Row} (k : check c v=true) :
    (v.map (value b l f)).sum=0 := by
  obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp k
  let r := v.filterMap reduce ++ c.flatMap (fun p => (terms p).filterMap reduce)
  have e := pairs_zero (value b l f) (r.mergeSort ordered) d
  rw [((List.mergeSort_perm r ordered).map _).sum_eq] at e
  have z (s : List Cut) (g : s.all permitted=true) :
      ((s.flatMap (fun p => (terms p).filterMap reduce)).map (value b l f)).sum=0 := by
    induction s with
    | nil => rfl
    | cons p s ih =>
      rw [List.all_cons,Bool.and_eq_true] at g
      rw [List.flatMap_cons,List.map_append,List.sum_append,h.reduced,h.term_zero p g.1,zero_add,ih g.2]
  unfold r at e
  rwa [List.map_append,List.sum_append,h.reduced,z c a,add_zero] at e

end
end Br4.Triples

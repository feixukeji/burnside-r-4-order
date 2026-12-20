import SlotExpansion

/-! The mark inventory forces the old weight and gives exactly one occurrence of the selected singleton. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {i s : ℕ} {μ : Mark i → Fin s} {c : Fin s}
variable {p : List (I×I)} {w t : List I} {a b z : I}
set_option maxHeartbeats 1100000

variable {f : I → Position s}

def labels (f : I → Position s) (w : List I) := w.map fun z => (f z).label
lemma Layout.once (h : Layout μ c f p t) : (labels f t).count c=1 := by
  have m := h.covers.nodup_iff.mpr (List.nodup_finRange _)
  have a := h.covers.mem_iff.mpr (List.mem_finRange c)
  have k : (names f p t).count c=1 := List.count_eq_one_of_mem m a
  rw [names,List.count_append,List.count_eq_zero.mpr] at k
  · simpa only [zero_add] using k
  intro b
  obtain ⟨⟨i,j⟩,m',e⟩ := List.mem_map.mp b
  exact (h.pair i j m').1 e

lemma pair_count {p : List (I×I)}
    (h : ∀ a b, (a,b)∈p → (f a).label ≠ c ∧ f b=⟨(f a).label,false⟩) :
    (labels f (LV.pack p t)).count c=(labels f t).count c := by
  induction p with
  | nil => rfl
  | cons j p ih =>
    rcases j with ⟨a,b⟩
    obtain ⟨k,r⟩ := h a b List.mem_cons_self
    rw [LV.pack,labels,List.map_cons,List.map_cons,r,List.count_cons_of_ne k,List.count_cons_of_ne k]
    exact ih (fun _ _ d => h _ _ (List.mem_cons_of_mem _ d))

lemma Layout.count (h : Layout μ c f p t) (q : w.Perm (LV.pack p t)) :
    (labels f w).count c=1 := by
  refine ((q.map (fun z => (f z).label)).count_eq (a:=c)).trans ?_
  exact (pair_count (p:=p) (t:=t) (f:=f)
    (fun x y m => ⟨(h.pair x y m).1,(h.pair x y m).2.1⟩)).trans h.once

lemma Layout.size_c (h : Layout μ c f p t) :
    (Polar.fiber μ c).length=2 := by
  have e := h.once
  have hit : c∈labels f t := List.count_pos_iff.mp (by omega)
  obtain ⟨x,g,m⟩ := List.mem_map.mp hit
  have k := h.rest x g
  rw [if_pos m] at k;exact k.2

lemma Layout.at_c (h : Layout μ c f p t) (q : w.Perm (LV.pack p t)) (m : a∈w)
    (e : (f a).label=c) : input f a=letter (x c) := by
  have u : a∈t := by
    have k := q.mem_iff.mp m
    rw [pack_right] at k
    rcases List.mem_append.mp k with v|v
    · have y := pair_count (t:=[]) (p:=p) (f:=f)
        (fun x y d => ⟨(h.pair x y d).1,(h.pair x y d).2.1⟩)
      exact (List.count_eq_zero.mp y (List.mem_map.mpr ⟨_,v,e⟩)).elim
    exact v
  have b := h.rest a u
  rw [if_pos e] at b
  rw [input,Position.slot,b.1,e,if_neg (by decide)]

lemma weight_list (μ : Mark i → Fin s) (f : I → Position s) (t : List I)
    (n : ∀ a∈t, if (f a).label=c then (f a).sq=false ∧ (Polar.fiber μ c).length=2
      else (Polar.fiber μ (f a).label).length=(f a).charge) :
    ((labels f t).flatMap (Polar.fiber μ)).length =
      cost (t.map (input f))+(labels f t).count c := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    have d := ih (fun _ m => n _ (List.mem_cons_of_mem _ m))
    rw [show labels f (a::t)=(f a).label::labels f t from rfl,List.flatMap_cons,
      List.length_append,d,List.map_cons,cost_cons,input,Position.weight,List.count_cons]
    have g := n a List.mem_cons_self
    by_cases e : (f a).label=c
    · rw [if_pos e] at g
      simp [Position.charge,g.1,e,g.2];unfold input at *;omega
    rw [if_neg e] at g
    simp only [g,beq_iff_eq,if_neg e];omega

lemma Layout.weight (h : Layout μ c f p t) (q : w.Perm (LV.pack p t)) :
    cost (w.map (input f))=i := by
  have b := (complete_fibers μ h.covers).length_eq
  rw [List.length_finRange] at b
  have z := h.once
  rw [cost_perm (q.map _)]
  suffices e : ((names f p t).flatMap (Polar.fiber μ)).length =
      cost ((LV.pack p t).map (input f))+(labels f t).count c by omega
  have k := h.pair
  have u := weight_list μ f t h.rest
  clear h q b
  induction p with
  | nil => exact u
  | cons j p ih =>
    rcases j with ⟨a,b⟩
    obtain ⟨_,m,n⟩ := k a b List.mem_cons_self
    rw [show names f ((a,b)::p) t=(f a).label::names f p t from rfl,List.flatMap_cons,
      List.length_append,n,ih (fun _ _ g => k _ _ (List.mem_cons_of_mem _ g)),
      LV.pack,List.map_cons,List.map_cons,cost_cons,cost_cons]
    have r : (input f b).idx=0 := by rw [input,m];rfl
    rw [r,show (input f a).idx+1=(f a).charge from Position.weight _];omega

end
end Br4.NextMark

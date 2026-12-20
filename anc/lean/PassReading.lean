import MarkSubstitution

/-! A descended scalar reading on a genuine profile and the reading one degree higher on fully marked slots. -/
namespace Br4.NextMark
open Burnside Forms Lists
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000
open scoped Br4.Polar

variable {μ : Mark (i+1) → Fin s} {P : Chart (i+1)} {t : Paired μ P}
abbrev sample (hi : 3≤ i) (P : Chart (i+1)) :=
  Polar.onTop (by omega) (read (by omega) P)

def sampled {hi : 3≤ i} (k : Polar.Pass hi t) :=
  Fold.after (Polar.evaluate s (i:=i) (by omega)) (Polar.scalar (Polar.passed k))

lemma on_actual {hi : 3≤ i} (k : Polar.Pass hi t) (onto : Function.Surjective μ)
    (u : Slot (B s)) (L : List (Slot (B s))) (d : u.idx+cost L=i) :
    Fold.value (law s) (sampled k) u L=
      (read (by omega) P (component (i+1) (Polar.expand μ (feed u.val L)))).toAdd := by
  have m := feed_mem (law s) u.mem L
  rw [d] at m
  have z := Graded.toL m (by omega)
  rw [Fold.value,read_idx _ _ _ _ d]
  change (Polar.passed k (if i=i then Polar.output s i (feed u.val L) else 1)).toAdd=_
  rw [if_pos rfl,Polar.output_at z]
  change (t.test hi (Br4.keep s i s (projectLayer _ _ ⟨_,z⟩))).toAdd=_
  rw [t.keep hi onto,t.on_element]

lemma cost_raised (μ : Mark (i+1) → Fin s) (L : List (Slot (B s))) :
    cost (L.map (Fold.raised (Polar.expand μ)))=cost L := by
  simp only [cost,List.map_map];rfl

lemma cost_append {A : Type} [Group A] (s t : List (Slot A)) : cost (s++t)=cost s+cost t := by
  simp only [cost,List.map_append,List.sum_append]

lemma on_top (hi : 3≤ i) (P : Chart (i+1)) (u : Slot (B (i+2))) (L : List (Slot (B (i+2))))
    (d : u.idx+cost L=i+1) :
    Fold.value (law _) (sample hi P) u L=
      (read (by omega) P (component (i+1) (feed u.val L))).toAdd := by
  have m := feed_mem (law _) u.mem L
  rw [d] at m
  have z := Graded.toL m (by omega)
  rw [Fold.value,sample,read_idx _ _ _ _ d,←feed,Polar.top_eq _ _ z,component_eq]

lemma raised_apply (μ : Mark (i+1) → Fin s) (u : Slot (B s)) (L : List (Slot (B s))) :
    Fold.raised (Polar.expand μ) (applyList (law _) u L)=
      applyList (law _) (Fold.raised (Polar.expand μ) u) (L.map (Fold.raised (Polar.expand μ))) := by
  induction L generalizing u with
  | nil => rfl
  | cons a l ih =>
    change Fold.raised _ (applyList (law _) (join (law _) u a) l)=_
    rw [ih,Fold.raised_join];rfl

lemma other_prefix {c : Fin s} {u : Slot (B s)} {l : List (Slot (B s))}
    (h : ∀ v∈u::l, other c v) {j : Mark (i+1)} (m : μ j=c) :
    avoids j (Fold.raised (Polar.expand μ) (applyList (law s) u l)) := by
  change Br4.erase _ j.val (Polar.expand μ (applyList (law s) u l).val)=Polar.expand μ (applyList (law s) u l).val
  rw [app_value]
  change Br4.erase _ j.val (Polar.expand μ (feed u.val l))=Polar.expand μ (feed u.val l)
  rw [feed_raised]
  apply erase_feed
  · exact (h _ List.mem_cons_self).fixed m
  intro v q
  obtain ⟨z,b,rfl⟩ := List.mem_map.mp q
  exact (h _ (List.mem_cons_of_mem _ b)).fixed m

end
end Br4.NextMark

import LayoutWeights

/-! The extra-mark calculation on a group word is exactly the contraction with two ordered actions at the chosen singleton. The raw version also applies to Engel generators. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {i s : ℕ} {μ : Mark i → Fin s} {c : Fin s}
variable {p : List (I×I)} {w t : List I} {a b z : I}
set_option maxHeartbeats 1100000

variable {f : I → Position s}

lemma clear_marks (μ : Mark i → Fin s) (e : c ∉ labels f w) :
    w.flatMap (subslots μ c f) = (w.map (input f)).map (Fold.raised (Polar.expand μ)) := by
  rw [List.map_map]
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [labels,List.map_cons,List.mem_cons,not_or] at e
    rw [List.flatMap_cons,ih e.2,List.map_cons,subslots,if_neg (Ne.symm e.1),List.singleton_append]
    rfl

lemma clear_slot (e : (f z).label≠c) : other c (input f z) := by
  refine ⟨_,e,?_⟩
  rw [input,Position.slot]
  split <;> tauto

lemma clear_other (e : c∉labels f w) (v : Slot (B s)) (h : v∈w.map (input f)) : other c v := by
  obtain ⟨a,k,rfl⟩ := List.mem_map.mp h
  exact clear_slot (fun z => e (List.mem_map.mpr ⟨a,k,z⟩))

variable {π : Mark (i+1) → Fin s} {P : Chart (i+1)} [DecidableEq I]

theorem Layout.colored (h : Layout π c f p t) (d : Circuit π c P) (hi : 3≤ i)
    (nd : (a::w).Nodup) (q : (a::w).Perm (LV.pack p t)) (off : (f a).label≠c) :
    capture hi π P (liftWord ((a::w).map (input f))) =
    normal (fun j => (f j).sq) p (a::w) (defaultPaint f c) := by
  rw [←h.formula d (by omega) nd q,h.slots_for q nd]
  have g := h.count q
  have m := h.weight q
  rw [show labels f (a::w)=(f a).label::labels f w from rfl,List.count_cons_of_ne off] at g
  obtain ⟨z,mz,r⟩ := List.mem_map.mp (show c∈labels f w from List.count_pos_iff.mp (by omega))
  have e := h.at_c q (List.mem_cons_of_mem _ mz) r
  obtain ⟨s,u,rfl⟩ := List.mem_iff_append.mp mz
  have clear : c ∉ labels f (s++u) := by
    rw [labels,List.map_append,List.map_cons,r,List.count_append,List.count_cons_self] at g
    rw [←List.count_eq_zero,labels,List.map_append,List.count_append];omega
  have g' := clear
  rw [labels,List.map_append,List.mem_append,not_or] at g'
  obtain ⟨x₀,x₁,eq⟩ := len_two h.size_c
  rw [List.map_cons,List.map_append,List.map_cons,e,cost_cons] at m
  rw [List.map_cons,List.map_append,List.map_cons,e,lift_cons,
    List.flatMap_cons,List.flatMap_append,List.flatMap_cons,
    clear_marks π (f:=f) g'.1,clear_marks π (f:=f) g'.2,subslots,if_neg off,subslots,if_pos r,
    eq,List.map_cons,List.map_cons,List.map_nil,List.singleton_append,List.cons_append,
    List.singleton_append]
  apply capture_at hi π P eq
  · intro v k
    rcases List.mem_cons.mp k with rfl|b
    · exact clear_slot off
    rw [←List.map_append] at b
    exact clear_other clear _ b
  omega

theorem Layout.sampled (h : Layout π c f p t) (d : Circuit π c P) (hi : 3≤ i)
    (nd : (a::w).Nodup) (q : (a::w).Perm (LV.pack p t)) (off : (f a).label≠c)
    (k : Polar.Pass hi d.toPaired) (onto : Function.Surjective π) :
    score (law s) (NextMark.sampled k) ((a::w).map (input f)) =
    normal (fun j => (f j).sq) p (a::w) (defaultPaint f c) := by
  have m := h.weight q
  rw [List.map_cons,cost_cons] at m
  rw [←h.colored d hi nd q off,List.map_cons,score_cons,sampled_at k onto (by omega),lift_cons]

end
end Br4.NextMark

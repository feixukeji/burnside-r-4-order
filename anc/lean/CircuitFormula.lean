import AlignedLayout

/-! Exactly one orientation remains in the group reading. The result consists of the ordinary pair sums and contractions with all unaffected inputs on the line. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {i s : ℕ} {μ : Mark i → Fin s} {c : Fin s}
variable {p : List (I×I)} {w t : List I} {a b z : I}
set_option maxHeartbeats 1100000

variable [DecidableEq I] {f : I → Position s} {g : Mark i → Tone} {P : Chart i}

theorem Layout.bad (h : Layout μ c f p t) (m : Conflict μ c g)
    (nd : w.Nodup) (q : w.Perm (LV.pack p t)) (o : Tone) :
    stageReading g o (stages μ f p) w (shades (fixed μ c f) g)=0 := by
  obtain ⟨j,hj,a,b,l,e,z⟩ := m
  have k := h.covers.mem_iff.mpr (List.mem_finRange j)
  rw [names,List.mem_append] at k
  rcases k with k|k
  · obtain ⟨⟨u,v⟩,mp,r⟩ := List.mem_map.mp k
    change (f u).label=j at r
    subst j
    apply conflict_zero nd (t:=t) (by rw [indices_stages];exact q)
    refine ⟨u,v,pairMarks (Polar.fiber μ (f u).label),
      List.mem_map.mpr ⟨(u,v),mp,rfl⟩,?_⟩
    have n := (h.pair _ _ mp).2.2
    rw [e,List.length_cons,List.length_cons,Position.charge] at n
    rw [e]
    match l with
    | [] | [_] => exact z
    | _::_::_ => simp at n;split at n <;> omega
  obtain ⟨u,r,rfl⟩ := List.mem_map.mp k
  have off : u∉LV.pack (indices (stages μ f p)) [] := by
    rw [indices_stages]
    have t := q.nodup_iff.mp nd
    rw [pack_right] at t
    exact fun m => (List.nodup_append.mp t).2.2 _ m _ r rfl
  exact vary_dead (q.mem_iff.mpr (LV.pack_mem _ r)) off (break_fixed h hj e z r)

theorem Layout.formula (h : Layout μ c f p t) (e : Circuit μ c P) (hi : 4≤ i)
    (nd : w.Nodup) (q : w.Perm (LV.pack p t)) :
    rated hi P (w.flatMap (enter (stages μ f p) (slots (fixed μ c f)))) =
    normal (fun z => (f z).sq) p w (defaultPaint f c) := by
  rw [read_stages hi P nd (t:=t) (by rw [indices_stages];exact q) h.complete,total,
    Finset.sum_eq_single_of_mem ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
  · rw [e.line,color_axis]
    exact h.empty e.empty q
  intro d hd n
  exact h.bad (e.bad d hd n) nd q _

end
end Br4.NextMark

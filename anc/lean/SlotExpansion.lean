import CircuitFormula

/-! The staged slots are precisely the group substitution on unchanged inputs and the ordered two actions at the selected singleton. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {i s : ℕ} {μ : Mark i → Fin s} {c : Fin s}
variable {p : List (I×I)} {w t : List I} {a b z : I}
set_option maxHeartbeats 1100000

variable {f : I → Position s}
def input (f : I → Position s) (a : I) := (f a).slot
def subslots (μ : Mark i → Fin s) (c : Fin s) (f : I → Position s) (a : I) :=
  if (f a).label=c then (Polar.fiber μ c).map unit
  else [Fold.raised (Polar.expand μ) (input f a)]

lemma Layout.free_slots (h : Layout μ c f p t) (k : z∈t) :
    slots (fixed μ c f) z=subslots μ c f z := by
  rw [slots,fixed,subslots]
  have n := h.rest _ k
  split
  · rename_i q
    rw [if_pos q] at n
    obtain ⟨a,b,e⟩ := len_two n.2
    simp [q,e,singleMarks,Tile.slot]
  rename_i q
  rw [if_neg q,Position.charge] at n
  split at n
  · rename_i sq
    obtain ⟨a,b,e⟩ := len_two n
    simp [e,q,singleMarks,Tile.slot,input,Position.slot,sq,Fold.raised_square,Polar.expand,lift_x]
  rename_i sq
  obtain ⟨a,e⟩ := List.length_eq_one_iff.mp n
  simp [e,singleMarks,Tile.slot,input,Position.slot,sq,Fold.raised_letter,Polar.expand,lift_x,unit]

lemma Layout.block_slots (h : Layout μ c f p t) (k : (a,b)∈p) :
    let d := pairMarks (Polar.fiber μ (f a).label)
    [d.first]=subslots μ c f a ∧ [d.second]=subslots μ c f b := by
  obtain ⟨ne,q,n⟩ := h.pair _ _ k
  rw [Position.charge] at n
  split at n
  · rename_i sq
    obtain ⟨u,v,w,r⟩ := len_three n
    simp [subslots,ne,q,input,Position.slot,sq,Fold.raised_letter,Fold.raised_square,
      pairMarks,r,PairInput.first,PairInput.second,tri,Polar.expand,lift_x]
  rename_i sq
  obtain ⟨u,v,r⟩ := len_two n
  simp [subslots,ne,q,input,Position.slot,sq,Fold.raised_letter,
    pairMarks,r,PairInput.first,PairInput.second,Polar.expand,lift_x]

variable [DecidableEq I]

lemma enter_values (μ : Mark i → Fin s) (f : I → Position s) {p : List (I×I)}
    (nd : (LV.pack p t).Nodup) {U V : I → Slots (i+1)} (m : ∀ a∈t, U a=V a)
    (h : ∀ a b, (a,b)∈p → let d := pairMarks (Polar.fiber μ (f a).label)
      [d.first]=V a ∧ [d.second]=V b) :
    ∀ a∈LV.pack p t, enter (stages μ f p) U a=V a := by
  induction p generalizing t U with
  | nil => exact m
  | cons i p ih =>
    rcases i with ⟨a,b⟩
    have d : LV.TwoNew a b (LV.pack p t) := ⟨nd⟩
    have o := stage_perm (stages μ f p) a b t
    rw [indices_stages] at o
    have r := h a b List.mem_cons_self
    let j := pairMarks (Polar.fiber μ (f a).label)
    have g : ∀ i∈a::b::t, patch U a b j.first j.second i = V i := by
      intro i k
      rcases List.mem_cons.mp k with rfl|k
      · rw [patch_left];exact r.1
      rcases List.mem_cons.mp k with rfl|k
      · rw [patch_right _ d.pair.ne];exact r.2
      have n := d.apart i (LV.pack_mem _ k)
      rw [patch_away _ n.1 n.2,m i k]
    intro i k
    exact ih (o.nodup_iff.mp nd) g (fun _ _ q => h _ _ (List.mem_cons_of_mem _ q)) _
      (o.mem_iff.mp k)

theorem Layout.slots_for (h : Layout μ c f p t) (q : w.Perm (LV.pack p t)) (d : w.Nodup) :
    w.flatMap (enter (stages μ f p) (slots (fixed μ c f)))=w.flatMap (subslots μ c f) := by
  apply List.flatMap_congr
  intro a m
  exact enter_values μ f (q.nodup_iff.mp d) (fun _ k => h.free_slots k)
    (fun _ _ k => h.block_slots k) _ (q.mem_iff.mp m)

end
end Br4.NextMark

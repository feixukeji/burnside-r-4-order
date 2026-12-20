import MarkLayout

/-! Evaluate all unresolved blocks in the empty orientation and any fixed square in a conflicting orientation. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {i s : ℕ} {μ : Mark i → Fin s} {c : Fin s}
variable {p : List (I×I)} {w t : List I} {a b z : I}
set_option maxHeartbeats 1100000

open Plane.Tone
variable {f : I → Position s} {g : Mark i → Tone}

lemma len_two {l : List I} (h : l.length=2) : ∃ x y, l=[x,y] := by
  match l with
  | [x,y] => exact ⟨x,y,rfl⟩
  | [] | [_] | _::_::_::_ => simp at h
lemma len_three {l : List I} (h : l.length=3) : ∃ x y z, l=[x,y,z] := by
  match l with
  | [x,y,z] => exact ⟨x,y,z,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at h

lemma pair_color {v : Position s} (h : (Polar.fiber μ v.label).length=v.charge+1)
    (m : Aligned μ g) : standard g v.sq (pairMarks (Polar.fiber μ v.label)) := by
  unfold Position.charge at h
  split at h
  · rename_i sq
    obtain ⟨x,y,z,k⟩ := len_three h
    have d := m.active _ _ _ _ k
    rw [k];exact ⟨d.1,d.2.1,d.2.2 _ List.mem_cons_self,sq⟩
  rename_i sq
  obtain ⟨x,y,k⟩ := len_two h
  have d := m.active _ _ _ _ k
  rw [k];exact ⟨d.1,d.2.1,by simpa using sq⟩

def defaultPaint (f : I → Position s) (c : Fin s) (a : I) : List Tone :=
  if (f a).label=c then [Tone.p,Tone.t] else [axis]

lemma Layout.default_at (h : Layout μ c f p t) (m : Aligned μ g) (k : z∈t) :
    shades (fixed μ c f) g z=defaultPaint f c z := by
  have b := h.rest _ k
  rw [shades,fixed,defaultPaint]
  split at b
  · rename_i n
    obtain ⟨x,y,e⟩ := len_two b.2
    have d := m.active _ _ _ _ e
    simp [n,e,singleMarks,Tile.tone,d.1,d.2.1]
  rename_i n
  unfold Position.charge at b
  split at b
  · obtain ⟨x,y,e⟩ := len_two b
    have d := m.active _ _ _ _ e
    simp [n,e,singleMarks,Tile.tone,d.1,d.2.1,Plane.bracket]
  obtain ⟨x,e⟩ := List.length_eq_one_iff.mp b
  simp [n,e,singleMarks,Tile.tone,m.single _ _ e]

variable [DecidableEq I]
theorem Layout.empty (h : Layout μ c f p t) (m : Aligned μ g)
    (q : w.Perm (LV.pack p t)) :
    stageReading g axis (stages μ f p) w (shades (fixed μ c f) g) =
      normal (fun z => (f z).sq) p w (defaultPaint f c) := by
  have z : ∀ a b d, (a,b,d) ∈ stages μ f p → standard g (f a).sq d := by
    intro a b d k
    obtain ⟨⟨r,t⟩,p,e⟩ := List.mem_map.mp k
    cases e
    exact pair_color (h.pair _ _ p).2.2 m
  rw [aligned_read z,indices_stages]
  exact normal_eq (fun _ k => h.default_at m k) q

omit [DecidableEq I] in
lemma break_fixed (h : Layout μ c f p t) {a b : Mark i} {l : List (Mark i)}
    (n : (f z).label≠c) (e : Polar.fiber μ (f z).label=a::b::l) (u : g a=g b) (k : z∈t) :
    shades (fixed μ c f) g z=[zero] := by
  have d := h.rest _ k
  rw [if_neg n,e,Position.charge,List.length_cons,List.length_cons] at d
  have r : l=[] := List.length_eq_zero_iff.mp (by split at d <;> omega)
  subst l
  have q : Plane.bracket (g b) (g b)=zero := by cases g b <;> rfl
  simp [shades,fixed,e,singleMarks,n,Tile.tone,u,q]

end
end Br4.NextMark

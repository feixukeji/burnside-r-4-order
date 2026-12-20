import EndTrace

/-! Contraction around a single actor in first position. The same identity holds at the ordered two-mark segment if the starting color is on the line. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {r i : ℕ} [DecidableEq I] {x y z : I} {w t s : List I}
set_option maxHeartbeats 1100000

open Plane.Tone

def Segment (r : Tone) (s : List Tone) := (∃ a, s=[a]) ∨ (r=axis ∧ s=[Tone.p,Tone.t])

lemma trace_segment {r : Tone} {s : Plane.W} (k : Segment r s) (o : Tone) (t : Plane.W) :
    LV.sweep (fun a b => Plane.comb r o (a::(s++b::t)))=Plane.comb r o (s++t) := by
  induction t using List.reverseRecOn generalizing o with
  | nil =>
    rcases k with ⟨z,rfl⟩|⟨rfl,rfl⟩
    · cases r <;> cases o <;> cases z <;> decide +kernel
    · cases o <;> decide +kernel
  | append_singleton t a ih =>
    simp only [←List.cons_append,←List.append_assoc,comb_append]
    exact ih _

variable {p : List (I × I)} {r : I} {f : Palette I}

def FirstTwo (p : List (I × I)) (r z : I) (f : Palette I) :=
  ∃ a, f r=[a] ∧ ((∃ d, f z=[d]) ∨ (r∉LV.pack p [] ∧ a=axis ∧ f z=[Tone.p,Tone.t]))

lemma FirstTwo.assigned {i j : I} (k : FirstTwo ((i,j)::p) r z f) (u v : Tone) :
    FirstTwo p r z (patch f i j u v) := by
  obtain ⟨a,m,t⟩ := k
  have sig (x : I) (h : ∃c, f x=[c]) : ∃c, patch f i j u v x=[c] := by
    rw [patch];split_ifs
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    exact h
  rcases t with g|⟨h,b,c⟩
  · obtain ⟨d,k⟩ := sig r ⟨_,m⟩
    exact ⟨d,k,Or.inl (sig z g)⟩
  simp only [LV.pack,List.mem_cons,not_or] at h
  refine ⟨a,by rw [patch_away _ h.1 h.2.1,m],?_⟩
  by_cases u₁ : z=i
  · subst z;exact .inl ⟨u,patch_left ..⟩
  by_cases u₂ : z=j
  · subst z;exact .inl ⟨v,by simp [patch,u₁]⟩
  right;exact ⟨h.2.2,b,by rw [patch_away _ u₁ u₂,c]⟩

lemma FirstTwo.local_step (k : FirstTwo [] r z f) (h : LV.TwoNew x y (r::z::w)) :
    LV.sweep (fun a b => played axis ((r::x::z::y::w).flatMap (patch f x y a b))) =
    played axis ((r::z::w).flatMap f) := by
  obtain ⟨a,u,v⟩ := k
  have g : Segment a (f z) := v.imp_right And.right
  obtain ⟨m,n⟩ := h.apart r List.mem_cons_self
  obtain ⟨e,d⟩ := h.apart z (by simp)
  have offx : x∉w := fun q => h.fresh.left (by simp [q])
  have offy : y∉w := fun q => h.fresh.right (by simp [q])
  simp only [List.flatMap_cons,patch_away _ m n,patch_away _ e d,patch_left,patch_right _ h.pair.ne,
    flat_patch _ _ _ offx offy,u,List.singleton_append,played]
  exact trace_segment g _ _

end
end Br4.NextMark

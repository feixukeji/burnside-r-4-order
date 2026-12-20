import TraceSegment

/-! An extra triple around the first actor can be contracted independently of all later assignments. The old root may itself belong to a different pair. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {r i : ℕ} [DecidableEq I] {x y z : I} {w t s : List I}
set_option maxHeartbeats 1100000

open Plane.Tone
lemma sweep_order (b : Bool) (G : Tone → Tone → Tone → Tone → F) :
    LV.sweep (fun x y => summed b (G x y)) =
      summed b (fun a c => LV.sweep (fun x y => G x y a c)) := by
  cases b <;> simp only [summed,LV.sweep,reduceCtorEq,if_false,if_true] <;> ac_rfl

variable {p : List (I × I)} {r : I} {f : Palette I}

lemma normal_cons (b : I → Bool) (x y : I) (p : List (I × I)) (w : List I) (f : Palette I) :
    normal b ((x,y)::p) w f = summed (b x) (fun a c => normal b p w (patch f x y a c)) := rfl

theorem FirstTwo.peel (k : FirstTwo p r z f) (h : LV.TwoNew x y (r::z::w))
    (d : ∀ i j, (i,j)∈p → LV.Remote x y i j) (b : I → Bool) (e : b x=true) :
    normal b ((x,y)::p) (r::x::z::y::w) f = normal b p (r::z::w) f := by
  induction p generalizing f with
  | nil =>
    rw [normal_cons,e]
    exact k.local_step h
  | cons i p ih =>
    rcases i with ⟨a,c⟩
    have t := d a c List.mem_cons_self
    have z₀ (u v : Tone) :
        LV.sweep (fun j l => normal b p (r::x::z::y::w) (patch (patch f a c u v) x y j l))=
        normal b p (r::z::w) (patch f a c u v) :=
      by simpa only [normal_cons,e,summed,if_true] using ih (k.assigned u v) (fun _ _ m => d _ _ (List.mem_cons_of_mem _ m))
    rw [normal_cons,e,summed,if_pos rfl,normal_cons]
    simp only [normal_cons,patch_comm _ t]
    rw [sweep_order]
    exact congrArg (summed _) (funext fun u => funext fun v => z₀ _ _)

theorem peel_selected {a : I} (h : LV.TwoNew x y (r::z::w))
    (k : (LV.pack p t).Perm (r::z::w)) (b : I→Bool) (e : b x=true)
    (off : a≠r) (fixed : r∉LV.pack p []) :
    normal b ((x,y)::p) (r::x::z::y::w) (solo a) = normal b p (r::z::w) (solo a) := by
  have d (i j : I) (q : (i,j)∈p) : LV.Remote x y i j :=
    h.remote_pair ((LV.pack_pair (k.nodup_iff.mpr h.nd) q).order k.symm)
  have f : FirstTwo p r z (solo a) := by
    refine ⟨axis,by simp [solo,off.symm],?_⟩
    by_cases r₁ : z=a
    · exact .inr ⟨fixed,rfl,by simp [solo,r₁]⟩
    exact .inl ⟨axis,by simp [solo,r₁]⟩
  exact f.peel h d b e

end
end Br4.NextMark

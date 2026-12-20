import VaryZero

/-! Evaluation in the unique contributing orientation. An ordinary pair gives the two orders in the plane. A triple gives the full contraction. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {r i : ℕ} [DecidableEq I] {x y z : I} {w t s : List I}
set_option maxHeartbeats 1100000

open Plane.Tone
variable {p : Stages I r} {g : Fin r → Tone} {o : Tone}

def summed (square : Bool) (R : Tone → Tone → F) :=
  if square then LV.sweep R else R Tone.p Tone.t + R Tone.t Tone.p

def contractAll (b : I → Bool) : List (I × I) → Palette I → (Palette I → F) → F
  | [], f, R => R f
  | (x,y)::l, f, R => summed (b x) fun a c => contractAll b l (patch f x y a c) R

def normal (b : I → Bool) (p : List (I × I)) (w : List I) (f : Palette I) :=
  contractAll b p f (fun h => played axis (w.flatMap h))

def standard (g : Fin r → Tone) (b : Bool) : PairInput r → Prop
  | .twice x y => g x=Tone.p ∧ g y=Tone.t ∧ b=false
  | .thrice x y z => g x=Tone.p ∧ g y=Tone.t ∧ g z=axis ∧ b=true

omit [DecidableEq I] in
lemma standard_run {b : Bool} {d : PairInput r} (k : standard g b d) (R : Tone → Tone → F) :
    d.run g R=summed b R := by
  cases d with
  | twice x y =>
    obtain ⟨a,e,rfl⟩ := k
    rw [PairInput.run,a,e];rfl
  | thrice x y z =>
    obtain ⟨a,e,t,rfl⟩ := k
    rw [PairInput.run,a,e,t];rfl

theorem aligned_read {b : I → Bool} (h : ∀ x y d, (x,y,d)∈p → standard g (b x) d)
    (f : Palette I) (w : List I) :
    stageReading g axis p w f=normal b (indices p) w f := by
  induction p generalizing f with
  | nil => rfl
  | cons j p ih =>
    rcases j with ⟨x,y,d⟩
    rw [stageReading,vary,standard_run (h _ _ _ List.mem_cons_self),normal,
      show indices ((x,y,d)::p)=(x,y)::indices p from rfl,contractAll]
    exact congrArg (summed _) (funext fun a => funext fun c =>
      ih (fun _ _ _ m => h _ _ _ (List.mem_cons_of_mem _ m)) (patch f x y a c))

lemma normal_eq {b : I → Bool} {p : List (I × I)} {f k : Palette I}
    (h : ∀ x∈t, f x=k x) (q : w.Perm (LV.pack p t)) :
    normal b p w f=normal b p w k := by
  induction p generalizing t f k with
  | nil =>
    change played axis (w.flatMap f) = played axis (w.flatMap k)
    rw [List.flatMap_congr (f:=f) (g:=k) (fun _ m => h _ (q.mem_iff.mp m))]
  | cons i p ih =>
    rcases i with ⟨x,y⟩
    rw [normal,normal,contractAll,contractAll]
    apply congrArg (summed _)
    funext a c
    have z : w.Perm (LV.pack p (x::y::t)) :=
      q.trans (((LV.pack_before _ _ _).cons x).trans (LV.pack_before _ _ _))
    apply ih _ z
    intro i m
    simp only [patch]
    split_ifs with u v
    · rfl
    · rfl
    exact h i (by simpa [u,v] using m)

end
end Br4.NextMark

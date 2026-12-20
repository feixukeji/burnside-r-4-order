import CircuitTest

/-! A conflict in an unresolved block gives zero for every word. The two equal summands cancel, and any remaining zero-colored position annihilates the comb. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {r i : ℕ} [DecidableEq I] {x y z : I} {w t s : List I}
set_option maxHeartbeats 1100000

open Plane.Tone
variable {p : Stages I r} {g : Fin r → Tone} {f : Palette I} {o : Tone}
omit [DecidableEq I] in
lemma zero_played (out : Tone) (s t : List Tone) : played out (s++zero::t)=0 := by
  cases s with
  | nil => exact comb_zero zero out t
  | cons a s =>
    rw [List.cons_append,played,Plane.comb,List.foldl_append];exact comb_zero _ _ _

lemma vary_dead (m : z∈w) (k : z∉LV.pack (indices p) []) (h : f z=[zero]) :
    stageReading g o p w f=0 := by
  induction p generalizing f with
  | nil =>
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp m
    rw [stageReading,vary,List.flatMap_append,List.flatMap_cons,h,List.singleton_append,zero_played]
  | cons i p ih =>
    rcases i with ⟨a,b,d⟩
    change z∉a::b::LV.pack (indices p) [] at k
    simp only [List.mem_cons,not_or] at k
    have b₀ (x y : Tone) :
        vary g p (patch f a b x y) (fun h => played o (w.flatMap h))=0 :=
      ih k.2.2 (by rw [patch_away _ k.1 k.2.1,h])
    rw [stageReading,vary]
    cases d <;> simp [PairInput.run,b₀]

def clash (g : Fin r → Tone) : PairInput r → Prop
  | .twice x y => g x=g y
  | .thrice x y _ => g x=g y

lemma failed_pair {d : PairInput r} (m : x∈w) (k : x∉LV.pack (indices p) [])
    (h : clash g d) (f : Palette I) :
    stageReading g o ((x,y,d)::p) w f=0 := by
  rw [stageReading,vary]
  cases d with
  | twice a b =>
    change g a=g b at h
    rw [PairInput.run,h,LV.two]
  | thrice a b c =>
    change g a=g b at h
    have z : Plane.bracket (g b) (g b)=zero := by cases g b <;> rfl
    rw [PairInput.run,h,z]
    rw [show ∀ u : Tone, vary g p (patch f x y zero u) (fun h => played o (w.flatMap h))=0 from
      fun u => vary_dead m k (patch_left ..),zero_add,LV.two]

omit [DecidableEq I] in
lemma pack_right (p : List (I × I)) (l : List I) :
    LV.pack p l=LV.pack p []++l := by
  induction p with
  | nil => rfl
  | cons j p ih =>
    rcases j with ⟨a,b⟩;rw [LV.pack,LV.pack,ih,List.cons_append,List.cons_append]

theorem conflict_zero (nd : w.Nodup) (q : w.Perm (LV.pack (indices p) t))
    (h : ∃ a b d, (a,b,d)∈p ∧ clash g d) (f : Palette I) : stageReading g o p w f=0 := by
  induction p generalizing t f with
  | nil => simp at h
  | cons j p ih =>
    rcases j with ⟨a,b,d⟩
    obtain ⟨u,v,k,e,g₀⟩ := h
    rcases List.mem_cons.mp e with eq|eq
    · cases eq
      have h : LV.TwoNew a b (LV.pack (indices p) t) := ⟨q.nodup_iff.mp nd⟩
      refine failed_pair (q.mem_iff.mpr List.mem_cons_self) ?_ g₀ _
      have n := h.fresh.left
      rw [pack_right] at n
      exact fun m => n (List.mem_append_left _ m)
    have z (x y : Tone) :
        vary g p (patch f a b x y) (fun h => played o (w.flatMap h))=0 :=
      ih (q.trans (stage_perm p a b t)) ⟨_,_,_,eq,g₀⟩ _
    rw [stageReading,vary]
    cases d <;> simp [PairInput.run,z]

end
end Br4.NextMark

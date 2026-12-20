import FourPorts

/-! If the two prescribed actors are at the ends, a second
pair contributes exactly for consecutive free terminals in order.
This counts cuts in the spine of the comb, including the end cuts. -/
namespace Br4.Plane
open Tone Port
variable {J : Type} [DecidableEq J] {s : List J} {a b : J}
set_option maxHeartbeats 1000000

def cross (s : List J) (a b : J) := comb p t (s.map (extra a b t p))

lemma cross_first (nd : (a::b::s).Nodup) :
    sym (cross (a::b::s)) a b = 1 := by
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  have eq : s.map (extra a b t p) = List.replicate s.length axis := by
    rw [←List.map_const']
    apply List.map_congr_left
    intro i hi
    simp [extra,put,(show i≠a by rintro rfl;exact nd.1.2 hi),(show i≠b by rintro rfl;exact nd.2.1 hi)]
  have z (w : W) : comb p t (p::w) = 0 := comb_zero zero t w
  simp only [sym,cross,List.map_cons,eq]
  have r : extra b a t p a = p := by simp [extra,put,nd.1.1]
  have k : extra a b t p b = p := by simp [extra,put,Ne.symm nd.1.1]
  rw [k,r,z,add_zero,show extra a b t p a = t by simp [extra,put]]
  change dot ((List.replicate s.length axis).foldl bracket p) t = 1
  rw [line_step];rfl

lemma cross_skip (nd : (a::b::s).Nodup) (i : J) (hi : i ∈ s) :
    sym (cross (a::b::s)) a i = 0 := by
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  have ai : a ≠ i := by rintro rfl;exact nd.1.2 hi
  have bi : b ≠ i := by rintro rfl;exact nd.2.1 hi
  have z (w : W) : comb p t (p::w) = 0 := comb_zero zero t w
  have u (w : W) : comb p t (t::axis::w) = 0 := comb_zero zero t w
  have r : extra i a t p a = p := by simp [extra,put,ai]
  have k : extra a i t p b = axis := by simp [extra,put,Ne.symm nd.1.1,bi]
  have e : extra a i t p a = t := by simp [extra,put]
  rw [sym,cross,cross,List.map_cons,List.map_cons,List.map_cons,r,k,e,z,u,add_zero]

lemma cross_rest (h : (a::s).Nodup) : both s (cross (a::s)) = both s (cross s) := by
  apply both_eq (List.nodup_cons.mp h).2
  intro i hi j hj _
  have ai : a ≠ i := by rintro rfl;exact (List.nodup_cons.mp h).1 hi
  have aj : a ≠ j := by rintro rfl;exact (List.nodup_cons.mp h).1 hj
  have k : extra i j t p a = axis := by simp [extra,put,ai,aj]
  rw [cross,List.map_cons,k]
  rfl

theorem count_cuts (h : (a::s).Nodup) :
    both (a::s) (cross (a::s)) = (s.length : F) := by
  induction s generalizing a with
  | nil => simp [both,wedge]
  | cons b s ih =>
    have z : (s.map (sym (cross (a::b::s)) a)).sum = 0 := by
      apply List.sum_eq_zero
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact cross_skip h j hj
    change ((b::s).map (sym (cross (a::b::s)) a)).sum + both (b::s) (cross (a::b::s)) = _
    rw [List.map_cons,List.sum_cons,z,add_zero,cross_first h,cross_rest h,
      ih (List.nodup_cons.mp h).2,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]

variable {I : Type} [DecidableEq I] {l w : List I} {x y : I}

def spine (w : List I) := basePoint::w.map actor ++ [tip]
omit [DecidableEq I] in
lemma spine_order (q : w.Perm l) : (spine w).Perm (ports l) :=
  ((List.perm_append_singleton _ _).trans ((q.map actor).cons tip)).cons _

lemma Fresh.at_ends (h : Fresh x y l) (q : w.Perm l) :
    both (ports l) (term x y (x::w++[y])) = ((w.length+1 : ℕ) : F) := by
  have g := spine_order q
  have a : (spine w).Nodup := g.nodup_iff.mpr (ports_nd h.nd)
  rw [←both_perm g]
  refine (both_eq (g:=cross (spine w)) a ?_).trans ?_
  · intro i _ j _ _
    have e (f : Port I → Tone) : w.map (polar x y f ∘ actor) = (w.map actor).map f := by
      rw [List.map_map]
      apply List.map_congr_left
      intro k hk
      obtain ⟨u,v⟩ := h.apart l (List.Subset.refl _) k (q.mem_iff.mp hk)
      simp [polar,put,u,v]
    rw [term,event,List.map_append,List.map_cons,List.map_singleton,e]
    have one (f : Port I → Tone) : (polar x y f ∘ actor) x = p := by simp [polar,put]
    have two (f : Port I → Tone) : (polar x y f ∘ actor) y = t := by simp [polar,put,h.diff.symm]
    rw [one,two,comb_append,cross,spine,List.map_append,List.map_cons,List.map_singleton,
      comb_append,comm t,comb,comb,List.foldl_cons,List.foldl_cons,comm p]
    rfl
  · unfold spine at a ⊢
    rw [List.cons_append] at a ⊢
    simpa using count_cuts a

end Br4.Plane

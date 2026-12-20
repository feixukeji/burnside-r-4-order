import CancelTiny

/-! Iteration for any number of disjoint pairs, including the two exceptional terminal sizes. -/
namespace Br4.LV
open Submodule Module
noncomputable section
variable {I C : Type} [DecidableEq I] [AddCommGroup C] [Module F C]
variable {x y z a b' : I} {l w s t : List I} {v : V I} {g : V I →ₗ[F] C}
set_option maxHeartbeats 1100000

def pack : List (I × I) → List I → List I
  | [], l => l
  | (x,y)::p, l => x::y::pack p l

def capacity (m : ℕ) := if m≤2 then 1 else Br4.b m+1

variable {p : List (I × I)}

omit [DecidableEq I] in
lemma pack_len (p : List (I × I)) (l : List I) :
    (pack p l).length = l.length + 2*p.length := by
  induction p with
  | nil => simp [pack]
  | cons i p ih => rcases i with ⟨x,y⟩;simp [pack,ih];omega

omit [DecidableEq I] in
lemma pack_mem (p : List (I × I)) (h : x∈l) : x∈pack p l := by
  induction p with
  | nil => exact h
  | cons i p ih => rcases i with ⟨a,b⟩;simp [pack,ih]

omit [DecidableEq I] in
lemma pack_pair (h : (pack p l).Nodup) (m : (x,y)∈p) : Pair x y (pack p l) := by
  induction p with
  | nil => simp at m
  | cons i p ih =>
    rcases i with ⟨a,b⟩
    rw [pack] at h ⊢
    have k : TwoNew a b (pack p l) := ⟨h⟩
    rcases List.mem_cons.mp m with e|e
    · cases e;exact k.pair
    have r := ih k.nd e
    exact ⟨h,by simp [r.left],by simp [r.right],r.ne⟩

def Cancels (g : V I →ₗ[F] C) (p : List (I × I)) (l : List I) :=
  ∀ x y, (x,y)∈p → Cancel x y (pack p l) g

lemma Cancels.tail (c : Cancels g ((x,y)::p) l) (len : 3≤(pack p l).length) :
    Cancels (g.comp (front x y)) p l := by
  have t : Cancel x y (x::y::pack p l) g := c _ _ List.mem_cons_self
  have d : TwoNew x y (pack p l) := ⟨t.pair.nd⟩
  intro i j m
  exact t.short (c _ _ (List.mem_cons_of_mem _ m)) (pack_pair d.nd m) len

lemma Cancel.finish_pair (h : Cancel x y (x::y::l) g) :
    finrank F ↥((words (x::y::l)).map g) ≤ capacity (l.length+1) := by
  cases l with
  | nil => exact last_two_bound h.pair h.S
  | cons a w =>
    cases w with
    | nil => exact h.three
    | cons b t =>
      rw [capacity,if_neg (by simp)]
      exact h.bound (by simp)

theorem Cancels.bound (c : Cancels g p l) (ne : p≠[]) :
    finrank F ↥((words (pack p l)).map g) ≤ capacity (l.length+1) := by
  induction p generalizing g with
  | nil => contradiction
  | cons i p ih =>
    rcases i with ⟨x,y⟩
    have h : Cancel x y (x::y::pack p l) g := c _ _ List.mem_cons_self
    cases p with
    | nil => exact h.finish_pair
    | cons j p =>
      rcases j with ⟨a,b⟩
      have t : Cancel a b (x::y::a::b::pack p l) g :=
        c _ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine (finrank_mono (h.remove t)).trans ?_
      by_cases e : 3≤(pack ((a,b)::p) l).length
      · exact ih (c.tail e) (by simp)
      rw [pack_len,List.length_cons] at e
      have u := List.length_eq_zero_iff.mp (show p.length=0 by omega)
      have r := List.length_eq_zero_iff.mp (show l.length=0 by omega)
      subst p l
      have nd : TwoNew x y [a,b] := ⟨h.pair.nd⟩
      have m : Pair a b [a,b] := (show TwoNew a b [] from ⟨nd.nd⟩).pair
      exact last_two_bound m (h.short_S t m)

end
end Br4.LV

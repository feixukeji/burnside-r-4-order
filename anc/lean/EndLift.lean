import Ports

/-! The end reading cuts out a proper subgroup which still contains
the two families of representatives. -/
namespace Br4.Plane
open Tone Finset Subgroup Port
noncomputable section
variable {I : Type} [DecidableEq I] {x y z : I} {l w a b : List I}
set_option maxHeartbeats 1000000

lemma Fresh.plain (h : Fresh x y l) (q : w.Perm l) :
    w.map (simple x y ∘ actor) = List.replicate w.length axis := by
  rw [←List.map_const']
  apply List.map_congr_left
  intro i hi
  obtain ⟨e,f⟩ := h.apart _ (List.Subset.refl _) i (q.mem_iff.mp hi)
  simp [simple,polar,put,e,f]

lemma line_step (k : ℕ) : (List.replicate k axis).foldl bracket p = p := by
  induction k with
  | zero => rfl
  | succ n ih => exact ih

lemma Fresh.live (h : Fresh x y l) (q : w.Perm l) :
    event (x::w++[y]) (simple x y) = 1 := by
  rw [event,List.map_append,List.map_cons,List.map_singleton,h.plain q]
  simp [simple,polar,put,h.diff.symm,comb,List.foldl_append,show bracket axis p = p by rfl,line_step]
  rfl

lemma Fresh.fail_first (h : Fresh x y l) (m : z ∈ l) (w : List I) :
    event (z::w) (simple x y) = 0 := by
  obtain ⟨u,v⟩ := h.apart _ (List.Subset.refl _) z m
  have a : simple x y (actor z) = axis := by simp [simple,polar,put,u,v]
  rw [event,List.map_cons,Function.comp_apply,a]
  exact (comb_zero axis axis (w.map (simple x y ∘ actor)))

lemma Fresh.fail_last (h : Fresh x y l) (m : z ∈ l) (w : List I) :
    event (w++[z]) (simple x y) = 0 := by
  obtain ⟨u,v⟩ := h.apart _ (List.Subset.refl _) z m
  have a : simple x y (actor z) = axis := by simp [simple,polar,put,u,v]
  rw [event,List.map_append,List.map_singleton,Function.comp_apply,a,comb_append]
  have e (u : Tone) : dot u zero = 0 := by cases u <;> rfl
  exact e _

lemma Fresh.adj_end (h : Fresh x y l) (ne : l ≠ []) (q : (a++b).Perm l) :
    h.ends (column _ (a++x::y::b)) = 1 := by
  rw [ends_col]
  cases a with
  | cons i a =>
    rw [List.cons_append,h.fail_first (q.mem_iff.mp (by simp)),ofAdd_zero]
  | nil =>
    induction b using List.reverseRecOn with
    | nil => exact (ne (List.perm_nil.mp q.symm)).elim
    | append_singleton a z _ =>
      exact congrArg Multiplicative.ofAdd (h.fail_last (z:=z) (q.mem_iff.mp (by simp)) (x::y::a))

lemma Fresh.U_end (h : Fresh x y l) (big : 2 ≤ l.length) (q : (a++[z]).Perm l) :
    h.ends (U _ a x y z) = 1 := by
  cases a with
  | nil => have eq := q.length_eq; simp at eq;omega
  | cons i a =>
    have m : i ∈ l := q.mem_iff.mp (by simp)
    simp only [U,map_mul,ends_col,List.cons_append,h.fail_first m,ofAdd_zero,mul_one]

def Fresh.inside (h : Fresh x y l) := h.ends.ker ⊓ span (x::y::l)

theorem Fresh.lifts (h : Fresh x y l) (big : 2 ≤ l.length) : Lifts h h.inside := by
  refine ⟨inf_le_right,?_,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨h.ends_D hv,h.D_mem hv⟩
  · intro a b q
    exact ⟨MonoidHom.mem_ker.mpr (h.adj_end (by intro g; simp [g] at big) q),word_of (insert_pair _ _ q)⟩
  · intro a z q
    exact ⟨MonoidHom.mem_ker.mpr (h.U_end big q),U_mem q _ _⟩

theorem Fresh.proper (h : Fresh x y l) : h.inside < span (x::y::l) := by
  refine lt_of_le_not_ge inf_le_right ?_
  intro sub
  have a : column _ (x::l++[y]) ∈ h.ends.ker := (sub (word_of ((List.perm_append_singleton y l).cons x))).1
  rw [MonoidHom.mem_ker,h.ends_col,h.live (.refl _)] at a
  exact absurd a (by decide)

theorem Fresh.refined (h : Fresh x y l) (big : 2 ≤ l.length) {d : ℕ}
    (correction : Nat.card (h.inside.map h.D) * d ≤ Nat.card ((span (x::y::l)).map h.D)) :
    Nat.card (span l) * Nat.card (span (x::l)) * Nat.card (span (x::l)) * 2 * d ≤
      Nat.card (span (x::y::l)) := by
  have s := h.lifts big
  have r := s.smaller
  have m := (Nat.mul_le_mul_right d r).trans correction
  have k := Nat.mul_le_mul (Nat.mul_le_mul_left (Nat.card (span l)) m) r
  have j := Nat.mul_le_mul_right 2 (k.trans (s.count (by intro g;simp [g] at big)))
  refine le_trans ?_ (j.trans (proper_double h.proper))
  exact le_of_eq (by ac_rfl)

theorem Fresh.one_more (h : Fresh x y l) (big : 2 ≤ l.length) :
    Nat.card (span l) * Nat.card (span (x::l)) * Nat.card (span (x::l)) * 2 ≤
      Nat.card (span (x::y::l)) := by
  haveI := finite_im (span (x::y::l)) h.D
  have g := h.refined big (d:=1) (by rw [mul_one];exact card_le_of_le (map_mono h.proper.le))
  rwa [mul_one] at g

end
end Br4.Plane

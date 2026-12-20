import ListLower
import ListsRun
import Small

/-! A numerical zero in a quotient model only gives a group relation after
proving injectivity on the relevant layer. The six-generator census closes
that gap. The seven-generator inequality only needs a lower witness. -/
namespace Br4.Lists
open Burnside Burnside.Model Subgroup
attribute [local irreducible] data proposals6

theorem seventh_lower : 2^85 ≤ full 7 6 := by
  have h := (rank_detected data six_covers).trans (detected_bound data 6)
  rw [lower_checks.2] at h
  exact h

theorem sixth_faithful : Function.Injective (detect data 5) := by
  apply detected_injective data five_covers
  rw [small_full 6 5 le_rfl,lower_checks.1]
  rfl

def wordSum (n : ℕ) (r : SumW) := (r.map (combAt n)).prod

lemma sum_mem {n : ℕ} {r : SumW} (h : ∀ w ∈ r, Covers n w) :
    wordSum n r ∈ L (B (n+1)) n ∧ wordSum n r ∈ joint (n+1) := by
  have aux : wordSum n r ∈ L (B (n+1)) n ⊓ joint (n+1) := by
    apply Subgroup.list_prod_mem
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact ⟨combAt_mem _ _ (h _ hw).1,combAt_full (h _ hw)⟩
  exact aux

lemma read_sum (a : ModelData) [Correct a] [Stable a] {n : ℕ} {r : SumW}
    (h : ∀ w ∈ r, Covers n w) :
    detect a n (onFull _ (sum_mem h).1 (sum_mem h).2) = XorRow.mk (xorList (value a n) r) := by
  induction r with
  | nil =>
    have zero : onFull _ (sum_mem h).1 (sum_mem h).2 = 1 := by
      apply Subtype.ext; apply Subtype.ext
      exact map_one (q _)
    rw [zero,map_one];rfl
  | cons w r ih =>
    have hw := h w List.mem_cons_self
    have hr (u) (hu : u ∈ r) := h u (List.mem_cons_of_mem _ hu)
    have e : onFull _ (sum_mem h).1 (sum_mem h).2 =
        onFull _ (combAt_mem _ _ hw.1) (combAt_full hw) *
        onFull _ (sum_mem hr).1 (sum_mem hr).2 := by
      apply Subtype.ext; apply Subtype.ext
      exact map_mul (q (n+1)) (combAt n w) (wordSum n r)
    have one : detect a n (onFull _ (combAt_mem _ _ hw.1) (combAt_full hw)) =
        XorRow.mk (value a n w) := read_combAt a hw.2.1 hw.1
    rw [e,map_mul,one,ih hr]
    rfl

lemma valid_source {r : SumW} (h : valid data r = true) :
    (∀ w ∈ r, w.Perm five) ∧ wordSum 5 r ∈ L (B 6) 6 ∧ wordSum 5 r ∈ joint 6 := by
  obtain ⟨allowed,zero⟩ := Bool.and_eq_true_iff.mp h
  have perm (w : W) (hw : w ∈ r) : w.Perm five :=
    List.mem_permutations.mp (by simpa using List.all_eq_true.mp allowed w hw)
  have good (w : W) (hw : w ∈ r) := five_covers.reorder (perm w hw)
  have eq := read_sum data good
  rw [beq_iff_eq.mp zero,show XorRow.mk 0 = 1 from rfl,← map_one (detect data 5)] at eq
  have tr := sixth_faithful eq
  refine ⟨perm,?_,(sum_mem good).2⟩
  exact q_kill.mp (congrArg (fun z : killed 6 5 6 => z.val.val) tr)

theorem source {r : SumW} (hr : r ∈ proposals6) :
    (∀ w ∈ r, w.Perm five) ∧ wordSum 5 r ∈ L (B 6) 6 ∧ wordSum 5 r ∈ joint 6 :=
  valid_source (List.all_eq_true.mp source_checks r hr)

end Br4.Lists

import CubicNorm

namespace Br4.Marks
open Burnside Subgroup
variable {r : ℕ} {A : Type*} [Group A] {I : Type*}

/-- A family ordered by a list may have repeated terms. Project onto
those terms annihilated by one deletion. -/
lemma sieve {N : Subgroup A} (e : BinaryNormal N) (g : A →* A)
    (f : I → A) (mem : ∀ i, f i ∈ N) (p : I → Bool)
    (rule : ∀ i, g (f i) = if p i then 1 else f i) (l : List I) :
    (l.map f).prod = ((l.filter p).map f).prod * g (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h : ((l.filter p).map f).prod ∈ N := by
      apply N.list_prod_mem
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact mem _
    rw [List.filter_cons,List.map_cons,List.prod_cons,map_mul,rule]
    split
    · rw [List.map_cons,List.prod_cons,one_mul,mul_assoc,←ih]
    · rw [←(e.comm (mem a) h).left_comm,←ih]

def b (r : ℕ) (i : Fin r) := mark r (x i)
abbrev plane (i : Fin r) := normalClosure ({b r i} : Set (M r))

lemma elementary (i : Fin r) : BinaryNormal (plane i) := fun _ h => marked i h
lemma plane_mem (i : Fin r) : b r i ∈ plane i := subset_normalClosure (Set.mem_singleton _)

lemma lawM (r : ℕ) : ExpFour (M r) := by
  intro v
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (radical r) v
  rw [←map_pow,law,map_one]

lemma deletion (i : Fin r) : ∃ f : M r →* M r, ∀ j,
    f (b r j) = if j=i then 1 else b r j := by
  apply universal (lawM r) (fun j => if j=i then 1 else b r j)
  intro j v hv
  split at hv
  · have le : normalClosure ({1} : Set (M r)) ≤ ⊥ := normalClosure_le_normal
      (by rintro _ (rfl : _ = (1:M r));exact one_mem _)
    rw [mem_bot.mp (le hv),one_pow]
  · exact elementary j v hv

lemma act_deleted (f : I → A) (g : A →* A) (i : I) (u : A)
    [DecidableEq I] (fixed : g u = u) (rule : ∀ j, g (f j) = if j=i then 1 else f j)
    (w : List I) :
    g (act f u w) = if i ∈ w then 1 else act f u w := by
  induction w generalizing u with
  | nil => simpa [act]
  | cons j t ih =>
    rw [act_cons]
    by_cases hj : j=i
    · subst j
      rw [if_pos List.mem_cons_self,act_map,br_map,fixed,rule,if_pos rfl]
      rw [show bracket u 1=1 by simp [bracket],act_one]
    · have h : g (bracket u (f j)) = bracket u (f j) := by
        rw [br_map,fixed,rule,if_neg hj]
      simpa only [List.mem_cons,Ne.symm hj,false_or] using ih _ h

lemma act_repeat (u : M r) (w : List (Fin r)) (dup : ¬w.Nodup) :
    act (b r) u w = 1 := by
  induction w using List.reverseRecOn with
  | nil => simp at dup
  | append_singleton l j ih =>
    rw [act_append]
    change bracket (act (b r) u l) (b r j) = 1
    by_cases h : j ∈ l
    · exact (br_one _ _).mpr ((elementary j).comm
        (act_mem_letter _ _ _ h (plane_mem j)) (plane_mem j))
    · have ht : ¬l.Nodup := fun e => dup (by
        simp only [List.nodup_append,List.nodup_singleton,e,true_and]
        intro x hx y hy ne
        rw [List.mem_singleton.mp hy] at ne
        exact h (ne ▸ hx))
      rw [ih ht]; simp [bracket]

lemma project_columns (l : Fin r) (u : M r) (hu : u ∈ plane l)
    (s : List (Fin r)) (avail : ∀ i ∈ s, ∃ f : M r →* M r,
      f u = u ∧ ∀ j, f (b r j) = if j=i then 1 else b r j)
    (L : List (List (Fin r))) (zero : combine (b r) u L = 1) :
    combine (b r) u (L.filter fun w => s.all (fun j => w.contains j)) = 1 := by
  induction s generalizing L with
  | nil => simpa using zero
  | cons i s ih =>
    obtain ⟨g,fixed,rule⟩ := avail i List.mem_cons_self
    have e := sieve (elementary l) g (act (b r) u) (fun w => act_mem hu _ w)
      (fun w => w.contains i) (fun w => by simpa using act_deleted (b r) g i u fixed rule w) L
    unfold combine at zero
    rw [zero,map_one,mul_one] at e
    have hp := ih (fun j hj => avail j (List.mem_cons_of_mem _ hj))
      (L.filter (fun w => w.contains i)) e.symm
    simpa only [List.filter_filter,List.all_cons,Bool.and_comm] using hp

end Br4.Marks

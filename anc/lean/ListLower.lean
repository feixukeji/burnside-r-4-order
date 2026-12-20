import ListAction

namespace Br4.Lists
open Burnside Burnside.Model Burnside.Binary Subgroup
attribute [local irreducible] Binary.bit topBit data

def Covers (n : ℕ) (w : W) : Prop := w.length = n ∧
  (∀ j ∈ w, j.val < n) ∧ (∀ i < n, ∃ j ∈ w, j.val=i)

lemma five_covers : Covers 5 five := by
  refine ⟨rfl,?_,?_⟩
  · simp [five]
  · intro i hi; interval_cases i <;> simp [five]

lemma six_covers : Covers 6 six := by
  refine ⟨rfl,fun i _ => i.isLt,?_⟩
  intro i hi
  exact ⟨⟨i,hi⟩,Model.letter_mem _,rfl⟩

lemma Covers.reorder {n : ℕ} {w z : W} (h : Covers n z) (hp : w.Perm z) : Covers n w := by
  refine ⟨hp.length_eq.trans h.1,fun j hj => h.2.1 _ (hp.mem_iff.mp hj),?_⟩
  intro i hi
  obtain ⟨j,hj,hji⟩ := h.2.2 i hi
  exact ⟨j,hp.mem_iff.mpr hj,hji⟩

lemma combAt_full {n : ℕ} {w : W} (h : Covers n w) :
    combAt n w ∈ joint (n+1) := by
  intro i hi
  have maprule (j : Fin (n+1)) :
      erase (n+1) i (x j) = if j.val = i then 1 else x j := by simp [erase]
  rw [combAt,map_comb _ _ (fun j => erase (n+1) i (x (label n j))) _ _ (fun _ _ => rfl)]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
  · obtain ⟨j,hj,he⟩ := h.2.2 _ lt
    have e : (label n j).val = i := (Nat.mod_eq_of_lt (by omega : j.val<n+1)).trans he
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hj
    rw [comb_append]
    generalize comb (fun j => erase (n+1) i (x (label n j))) (erase (n+1) i (x (Fin.last n))) s = a
    change comb (fun j => erase (n+1) i (x (label n j))) (bracket a (erase (n+1) i (x (label n j)))) t = 1
    rw [maprule,if_pos e,show bracket a 1 = 1 by simp [bracket],comb_one]
  · rw [maprule,Fin.val_last,if_pos rfl,comb_one]

def onFull {n : ℕ} (u : B n.succ) (mem : u ∈ L (B n.succ) n) (h : u ∈ joint n.succ) :
    killed n.succ n n.succ := by
  refine ⟨projectLayer _ _ ⟨u,mem⟩,?_⟩
  intro j hj
  apply Subtype.ext
  change q (n+1) (erase _ j u) = 1
  rw [h j hj,map_one]

noncomputable def detect (a : ModelData) [Correct a] [Stable a] (n : ℕ) :=
  (read n (probe a n)).restrict (killed (n+1) n (n+1))

lemma hit (a : ModelData) [Correct a] [Stable a] {n : ℕ} {w : W} (h : Covers n w) :
    XorRow.mk (value a n w) ∈ (detect a n).range :=
  ⟨onFull _ (combAt_mem n w h.1) (combAt_full h), read_combAt a h.2.1 h.1⟩

lemma rank_inside (S : Subgroup XorRow) (a : ModelData) (n : ℕ) (l : SumW)
    (h : ∀ w ∈ l, XorRow.mk (value a n w) ∈ S) (k : ℕ) :
    Inside S (l.foldl (fun z w => addRow z (value a n w)) (empty k)).piv := by
  suffices aux : ∀ s, Inside S s.piv →
      Inside S (l.foldl (fun z w => addRow z (value a n w)) s).piv from
    aux _ (inside_empty _ _)
  induction l with
  | nil => exact fun _ t => t
  | cons w l ih =>
    intro s hs
    apply ih (fun t ht => h t (by simp [ht]))
    exact inside_add hs (h w (by simp))

theorem rank_detected (a : ModelData) [Correct a] [Stable a] {n : ℕ} {w : W}
    (h : Covers n w) : 2^rankOf a w ≤ Nat.card (detect a n).range := by
  let S := (detect a n).range
  letI : Finite S := Finite.of_surjective _ (detect a n).rangeRestrict_surjective
  let k := cap n - cap (n+1)
  have hx (z) (hz : z ∈ w.permutations) := hit a (h.reorder (List.mem_permutations.mp hz))
  obtain ⟨t,card,mem⟩ := Model.double (rank_inside S a n _ hx k) k
  let f : ↥t → S := fun i => ⟨⟨i.val⟩,(mem _ i.property).2⟩
  have inj : Function.Injective f := fun _ _ e =>
    Subtype.ext (congrArg (fun v : S => v.val.val) e)
  have low := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,card] at low
  unfold rankOf
  rw [h.1]
  exact low

lemma detected_bound (a : ModelData) [Correct a] [Stable a] (n : ℕ) :
    Nat.card (detect a n).range ≤ full (n+1) n :=
  Nat.card_le_card_of_surjective _ (detect a n).rangeRestrict_surjective

theorem detected_injective (a : ModelData) [Correct a] [Stable a] {n : ℕ} {w : W}
    (h : Covers n w) (size : full (n+1) n = 2^rankOf a w) :
    Function.Injective (detect a n) := by
  let f := detect a n
  have eq : Nat.card (killed (n+1) n (n+1)) = Nat.card f.range :=
    le_antisymm (size.le.trans (rank_detected a h)) (detected_bound a n)
  letI : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  have inj : Function.Injective f.rangeRestrict :=
    (Finite.injective_iff_surjective_of_equiv (Finite.card_eq.mp eq).some).mpr
      f.rangeRestrict_surjective
  exact fun _ _ e => inj (Subtype.ext e)

end Br4.Lists

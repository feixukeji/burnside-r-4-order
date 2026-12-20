import Words
import Burnside.OrderTheorem

namespace Br4
open Burnside Subgroup Finset

def totalWords (r i : ℕ) : Subgroup (B r) :=
  closure {g | ∃ k ≥ i, ∃ z, range r ⊆ letters r k z ∧ g = word r k z}

def joint (r : ℕ) : Subgroup (B r) where
  carrier := {g | ∀ j < r, erase r j g = 1}
  one_mem' := fun _ _ => map_one _
  mul_mem' := by
    intro a b ha hb j hj
    rw [map_mul,ha j hj,hb j hj,one_mul]
  inv_mem' := by
    intro a ha j hj
    rw [map_inv,ha j hj,inv_one]

lemma joint_words (r i : ℕ) : totalWords r i ≤ joint r := by
  rw [totalWords,closure_le]
  rintro _ ⟨k,_,z,hz,rfl⟩ j hj
  rw [erase_word,if_pos (hz (mem_range.mpr hj))]

lemma lift_layer {r i : ℕ} {g : B r} (h : g ∈ joint r) (mem : g ∈ L (B r) i) :
    ∃ u ∈ totalWords r i, u⁻¹ * g ∈ L (B r) (i+1) := by
  let y : layer r i := ⟨_,mem_map_of_mem _ mem⟩
  have hy : y ∈ killed r i r := by
    intro j hj
    apply Subtype.ext
    change q (i+1) (erase r j g) = 1
    rw [h j hj,map_one]
  have sub : killed r i r ≤ ((totalWords r i).map (q (i+1))).comap (layer r i).subtype := by
    rw [kernel_eq_span,closure_le]
    rintro _ ⟨z,hz,rfl⟩
    exact mem_map_of_mem _ (subset_closure ⟨i,le_rfl,z,hz,rfl⟩)
  obtain ⟨u,hu,e⟩ := sub hy
  exact ⟨u,hu,q_eq.mp e⟩

/-- Lemma 4 at the group level. Nilpotence gives an equality in the actual
group, hence also in every finite truncation. -/
theorem full_word_expansion (r i : ℕ) :
    joint r ⊓ L (B r) i = totalWords r i := by
  apply le_antisymm
  · let N := Group.nilpotencyClass (B r)
    have e : L (B r) N = ⊥ := lowerCentralSeries_nilpotencyClass
    by_cases hi : i ≤ N
    · induction hi using Nat.decreasingInduction with
      | self => simp [e]
      | of_succ k hk ih =>
        intro g hg
        obtain ⟨u,hu,mem⟩ := lift_layer hg.1 hg.2
        have sub : totalWords r (k+1) ≤ totalWords r k := by
          apply Subgroup.closure_mono
          rintro _ ⟨n,hn,z,hz,rfl⟩
          exact ⟨n,by omega,z,hz,rfl⟩
        have rest := sub (ih (show u⁻¹ * g ∈ joint r ⊓ L (B r) (k+1) from
          ⟨(joint r).mul_mem ((joint r).inv_mem (joint_words _ _ hu)) hg.1, mem⟩))
        simpa using (totalWords r k).mul_mem hu rest
    · have b : L (B r) i ≤ L (B r) N := lowerCentralSeries_antitone (by omega)
      rw [e] at b
      exact inf_le_right.trans (b.trans bot_le)
  · refine le_inf (joint_words r i) ?_
    rw [totalWords,closure_le]
    rintro _ ⟨k,hk,z,_,rfl⟩
    exact down ((spans_words r k).mem z) hk

variable {A : Type*} [Group A] {r i h : ℕ}
def degree (w : ℕ → ℕ) (r i : ℕ) (z : Inputs r i) :=
  i + ∑ j ∈ letters r i z, w j

lemma deg_step (w : ℕ → ℕ) (z : Inputs r i) (j : Fin r) :
    degree w r (i+1) (z,j) ≤ degree w r i z + w j.val + 1 := by
  simp only [degree,letters]
  by_cases hj : j.val ∈ letters r i z
  · rw [insert_eq_of_mem hj]; omega
  · rw [sum_insert hj]; omega

def hasWeights (w : ℕ → ℕ) (f : B r →* A) :=
  ∀ j : Fin r, f (x j) ∈ L A (w j.val)

lemma word_weight {w : ℕ → ℕ} {f : B r →* A} (hf : hasWeights w f)
    (z : Inputs r i) : f (word r i z) ∈ L A (degree w r i z) := by
  induction i with
  | zero =>
    change Fin r at z
    simpa [word,degree,letters] using hf z
  | succ i ih =>
    change Inputs r i × Fin r at z
    rw [word,br_map]
    exact down (br_weight (ih z.1) (hf z.2)) (deg_step w _ _)

theorem weighted {w : ℕ → ℕ} {f : B r →* A} (hf : hasWeights w f)
    {g : B r} (hg : g ∈ joint r) (hi : g ∈ L (B r) i) :
    f g ∈ L A (i + ∑ j ∈ range r, w j) := by
  have sub : totalWords r i ≤ (L A (i + ∑ j ∈ range r, w j)).comap f := by
    rw [totalWords,closure_le]
    rintro _ ⟨k,hk,z,hz,rfl⟩
    exact down (word_weight hf z) (Nat.add_le_add hk (sum_le_sum_of_subset hz))
  rw [←full_word_expansion] at sub
  exact sub ⟨hg,hi⟩

lemma word_change {w : ℕ → ℕ} {f g : B r →* A} (hf : hasWeights w f) (hg : hasWeights w g)
    (e : ∀ j : Fin r, q (w j.val + h) (f (x j)) = q (w j.val + h) (g (x j)))
    (z : Inputs r i) :
    q (degree w r i z + h) (f (word r i z)) = q (degree w r i z + h) (g (word r i z)) := by
  induction i with
  | zero =>
    change Fin r at z
    rw [show degree w r 0 z = w z.val by simp [degree,letters]]
    exact e z
  | succ i ih =>
    change Inputs r i × Fin r at z
    obtain ⟨u,j⟩ := z
    have p := deg_step w u j
    simp only [word,br_map]
    exact (q_br_left (k:=degree w r (i+1) (u,j)+h) (ih u) (hf j) (by omega)).trans
      (q_br_right (k:=degree w r (i+1) (u,j)+h) (e j) (word_weight hg u) (by omega))

/-- Difference estimate on a relation after weighted substitution. -/
theorem weighted_change {w : ℕ → ℕ} {f g : B r →* A} (hf : hasWeights w f)
    (hg : hasWeights w g)
    (e : ∀ j : Fin r, q (w j.val + h) (f (x j)) = q (w j.val + h) (g (x j)))
    {u : B r} (hu : u ∈ joint r) (hi : u ∈ L (B r) i) :
    q (i + (∑ j ∈ range r, w j) + h) (f u) =
      q (i + (∑ j ∈ range r, w j) + h) (g u) := by
  let N := i + (∑ j ∈ range r, w j) + h
  have sub : totalWords r i ≤ ((q N).comp f).eqLocus ((q N).comp g) := by
    rw [totalWords,closure_le]
    rintro _ ⟨k,hk,z,hz,rfl⟩
    exact q_down (word_change hf hg e z) (Nat.add_le_add (Nat.add_le_add hk (sum_le_sum_of_subset hz)) le_rfl)
  rw [←full_word_expansion] at sub
  exact sub ⟨hu,hi⟩
end Br4

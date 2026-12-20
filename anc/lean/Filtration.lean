import Substitution

/-! Lemmas 3 and 4 with square inputs. D i is the paper's D_(i+1). -/
namespace Br4
open Burnside Subgroup Finset

def D (A : Type*) [Group A] : ℕ → Subgroup A
  | 0 => ⊤
  | 1 => closure (Set.range (fun u : A => u^2))
  | n+2 => L A (n+2)

variable {A : Type*} [Group A] {i j : ℕ} {u v : A}

lemma square_mem (u : A) : u^2 ∈ D A 1 := subset_closure ⟨u,rfl⟩

lemma L_le_D (A : Type*) [Group A] (i : ℕ) : L A i ≤ D A i := by
  rcases i with _|_|i
  · exact le_top
  · rw [step]
    apply commutator_le.mpr
    intro u _ v _
    have h : ⁅u,v⁆ = u^2 * (u⁻¹*v)^2 * (v⁻¹)^2 := by
      rw [commutatorElement_def]; simp only [pow_two]; group
    rw [h]
    exact (D A 1).mul_mem ((D A 1).mul_mem (square_mem _) (square_mem _)) (square_mem _)
  · exact le_rfl

lemma D_anti (A : Type*) [Group A] : Antitone (D A) := by
  apply antitone_nat_of_succ_le
  intro i
  rcases i with _|_|i
  · exact le_top
  · exact (lowerCentralSeries_antitone (G:=A) (by decide : 1 ≤ 2)).trans (L_le_D _ 1)
  · exact lowerCentralSeries_antitone (Nat.le_succ (i+2))

lemma right_squares (e : ExpFour A) (hu : u ∈ L A i) (hv : v ∈ D A 1) :
    bracket u v ∈ L A (i+2) := by
  rw [←q_kill,br_map,br_one]
  induction hv using Subgroup.closure_induction with
  | mem v hv =>
    obtain ⟨x,rfl⟩ := hv
    rw [←br_one,←br_map,q_kill]
    exact br_y_sq_mem e hu x
  | one => simp
  | mul a b _ _ x y => rw [map_mul]; exact x.mul_right y
  | inv a _ x => rw [map_inv]; exact x.inv_right

lemma left_squares (e : ExpFour A) (hu : u ∈ D A 1) (hv : v ∈ L A i) :
    bracket u v ∈ L A (i+2) := by
  rw [←br_swap]
  exact (L A _).inv_mem (right_squares e hv hu)

lemma two_squares (e : ExpFour A) (hu : u ∈ D A 1) (hv : v ∈ D A 1) :
    bracket u v ∈ L A 3 := by
  rw [←q_kill,br_map,br_one]
  induction hv using Subgroup.closure_induction with
  | mem v hv =>
    obtain ⟨x,rfl⟩ := hv
    rw [←br_one,←br_map,q_kill,br_sq]
    have h := left_squares e hu (all_zero x)
    exact (L A _).mul_mem (down (sq_shift e 1 h) (by decide)) (next_mem h x)
  | one => simp
  | mul a b _ _ x y => rw [map_mul]; exact x.mul_right y
  | inv a _ x => rw [map_inv]; exact x.inv_right

lemma D_br (e : ExpFour A) (hu : u ∈ D A i) (hv : v ∈ D A j) :
    bracket u v ∈ D A (i+j+1) := by
  apply L_le_D
  rcases i with _|_|i <;> rcases j with _|_|j
  · exact br_base _ _
  · exact right_squares e (all_zero u) hv
  · exact br_weight (all_zero u) (show v ∈ L A (j+2) from hv)
  · exact left_squares e hu (all_zero v)
  · exact two_squares e hu hv
  · rw [show 1+(j+2)+1=j+2+2 by omega]
    exact left_squares e hu (show v ∈ L A (j+2) from hv)
  · exact br_weight (i:=i+2) (j:=0) (show u ∈ L A (i+2) from hu) (all_zero v)
  · exact right_squares e (show u ∈ L A (i+2) from hu) hv
  · exact br_weight (show u ∈ L A (i+2) from hu) (show v ∈ L A (j+2) from hv)

lemma D_square (e : ExpFour A) (hu : u ∈ D A i) : u^2 ∈ D A (i+1) := by
  rcases i with _|_|i
  · exact square_mem _
  · change u^2 ∈ L A 2
    induction hu using Subgroup.closure_induction with
    | mem u h =>
      obtain ⟨x,rfl⟩ := h
      rw [←pow_mul,show 2*2=4 from rfl,e]
      exact one_mem _
    | one => simp
    | mul a b ha hb x y =>
      have comm : Commute (q 2 a) (q 2 b) := by
        rw [←br_one,←br_map,q_kill]
        exact right_squares e (all_zero a) hb
      rw [←q_kill,map_pow,map_mul,comm.mul_pow,←map_pow,←map_pow,q_kill.mpr x,q_kill.mpr y,one_mul]
    | inv a _ x => rw [inv_pow]; exact (L A 2).inv_mem x
  · exact down (sq_shift e (i+1) hu) (by omega)

theorem D_recursion (e : ExpFour A) (i : ℕ) :
    D A (i+1) = closure ((fun x : A => x^2) '' (D A i : Set A)) ⊔ ⁅D A i, ⊤⁆ := by
  apply le_antisymm
  · rcases i with _|i
    · simp only [D,coe_top,Set.image_univ]
      exact le_sup_left
    · apply le_sup_of_le_right
      rw [D,step]
      exact commutator_mono (L_le_D _ _) le_rfl
  · apply sup_le
    · rw [closure_le]
      rintro _ ⟨u,hu,rfl⟩
      exact D_square e hu
    · apply commutator_le.mpr
      intro a ha b _
      simpa only [br_inv,inv_inv] using D_br e ((D A i).inv_mem ha)
        (show b⁻¹ ∈ D A 0 from mem_top _)

lemma adjoint_square (e : ExpFour A) (hu : u ∈ D A i) (v : A) :
    q (i+3) (bracket u (v^2)) = q (i+3) (bracket (bracket u v) v) := by
  rw [br_sq,map_mul]
  have h : bracket u v ∈ L A (i+1) := by
    rcases i with _|_|i
    · exact br_base _ _
    · exact left_squares e hu (all_zero _)
    · exact next_mem (show u ∈ L A (i+2) from hu) v
  rw [q_kill.mpr (sq_shift e i h),one_mul]

variable {r : ℕ}
theorem weighted_D (e : ExpFour A) (w : ℕ → ℕ) (f : B r →* A)
    (hf : ∀ j : Fin r, f (x j) ∈ D A (w j.val))
    {g : B r} (hg : g ∈ joint r) (hi : g ∈ L (B r) i) :
    f g ∈ D A (i + ∑ j ∈ range r, w j) := by
  have term (k : ℕ) (z : Inputs r k) :
      f (word r k z) ∈ D A (degree w r k z) := by
    induction k with
    | zero =>
      change Fin r at z
      rw [show degree w r 0 z = w z.val by simp [degree,letters]]
      exact hf z
    | succ k ih =>
      change Inputs r k × Fin r at z
      obtain ⟨u,j⟩ := z
      simp only [word,br_map]
      exact D_anti A (deg_step w u j) (D_br e (ih u) (hf j))
  have sub : totalWords r i ≤ (D A (i + ∑ j ∈ range r, w j)).comap f := by
    rw [totalWords,closure_le]
    rintro _ ⟨k,hk,z,hz,rfl⟩
    exact D_anti A (Nat.add_le_add hk (sum_le_sum_of_subset hz)) (term k z)
  rw [←full_word_expansion] at sub
  exact sub ⟨hg,hi⟩

end Br4

namespace Br4
open Burnside Subgroup

lemma square_congr {A : Type*} [Group A] (e : ExpFour A) (a b : A)
    (hab : a⁻¹*b ∈ D A 1) : q 2 (a^2) = q 2 (b^2) := by
  let u := a⁻¹*b
  have c : Commute (q 2 a) (q 2 u) := by
    rw [←br_one,←br_map,q_kill]
    exact right_squares e (all_zero a) hab
  have v : q 2 (u^2) = 1 := q_kill.mpr (D_square e hab)
  have b' : b = a*u := by simp [u]
  rw [b',map_pow,map_pow,map_mul,c.mul_pow,←map_pow _ u,v,mul_one]

lemma own_square {A : Type*} [Group A] (a : A) : bracket a (a^2) = 1 :=
  (br_one _ _).mpr ((Commute.refl a).pow_right 2)

end Br4

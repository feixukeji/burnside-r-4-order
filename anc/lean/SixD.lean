import Mathlib.Tactic.IntervalCases
import GradedD

/-! The multilinear cubic and its six-term specialization, transported
to homogeneous inputs of arbitrary positive degrees by weighted substitution. -/
namespace Br4.Graded
open Burnside Finset Marks
variable {A : Type*} [Group A] {r : ℕ}

theorem weighted_cubic_D (lawA : ExpFour A) (f : Fin r → A) (weight : ℕ → ℕ)
    (hf : ∀ i : Fin r, f i ∈ D A (weight i.val)) (hr : 2 ≤ r) (l : Fin r)
    (s w t : List (Fin r)) (hw : w.Nodup) (fresh : ∀ i ∈ w, i ≠ l ∧ i ∉ s)
    (cover : ∀ i : Fin r, i ∈ l::(s++w++t)) :
    context f l s w t ∈ D A (r + ∑ j ∈ range r, weight j) := by
  have hwf : ∀ i : Fin r, lift lawA f (x i) ∈ D A (weight i.val) := by
    intro i;rw [lift_x];exact hf _
  have h := weighted_D lawA weight (lift lawA f) hwf (joint_context l s w t cover)
    (cubic_relation hr l s w t hw fresh cover)
  unfold context at *
  rw [map_list_prod,List.map_map] at h
  simp only [Function.comp_def,act_map,lift_x] at h
  exact h

def sigma (u a b c : A) :=
  term u a b c * (term u a c b * (term u b a c * (term u b c a * (term u c a b * term u c b a))))

theorem sigma_zero {i j k l : ℕ} (lawA : ExpFour A) {u a b c : A}
    (hu : u ∈ D A i) (ha : a ∈ D A j) (hb : b ∈ D A k) (hc : c ∈ D A l) :
    q (i+j+k+l+4) (sigma u a b c) = 1 := by
  let f (z : Fin 4) := if z=0 then u else if z=1 then c else if z=2 then b else a
  let w (z : ℕ) := if z=0 then i else if z=1 then l else if z=2 then k else j
  have hw (z : Fin 4) : f z ∈ D A (w z.val) := by
    obtain ⟨z,hz⟩ := z
    interval_cases z
    · exact hu
    · exact hc
    · exact hb
    · exact ha
  have h := weighted_cubic_D lawA f w hw (by decide) 0 [] [1,2,3] [] (by decide)
    (by decide) (by decide)
  have e : shuffles ([1,2,3] : List (Fin 4)) =
      [[3,2,1],[3,1,2],[2,3,1],[2,1,3],[1,3,2],[1,2,3]] := by
    set_option maxRecDepth 5000 in decide
  have z : 4 + ∑ v ∈ range 4, w v = i+j+k+l+4 := by
    norm_num [sum_range_succ,w];omega
  rw [context,e,z] at h
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h
  exact kill h (by omega) le_rfl

lemma term_mem {i j k l : ℕ} {u a b c : A} (e : ExpFour A) (hu : u ∈ D A i) (ha : a ∈ D A j)
    (hb : b ∈ D A k) (hc : c ∈ D A l) :
    term u a b c ∈ D A (i+j+k+l+3) := by
  rw [show i+j+k+l+3=i+j+1+k+1+l+1 by omega]
  exact D_br e (D_br e (D_br e hu ha) hb) hc

end Br4.Graded

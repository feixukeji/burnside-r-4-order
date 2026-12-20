import FaceOrbit
import FaceCollapse

/-! The singleton candidates in the first repeated weight transform
under arbitrary permutations in the actual layer. -/
namespace Br4.Face
open Burnside Forms Polar LV Fold Finset
noncomputable section
variable {r i : ℕ}
set_option maxHeartbeats 1800000

def single (h : 4 ≤ r) (j : Fin r) : Result r r :=
  vertex (law r) (evaluate r (by omega)) x [] univ j

lemma single_profile (h : 4 ≤ r) (j : Fin r) :
    ∃ p : Profile r r, admissible p ∧ ordinary p=univ ∧ doubles p={j} ∧
      pointAt (by omega) p = single h j := by
  obtain ⟨p,k,g⟩ := make_profile (i:=r) (subset_univ ({j} : SetOf r)) (by simp)
  have a : ordinary p=univ := congrArg Sigma.fst g
  have b : doubles p={j} := congrArg (fun t : Shape r => t.2) g
  refine ⟨p,(in_bounded p).mp k,a,b,?_⟩
  simp [pointAt,keyAt,key,a,b,single,vertex,source,sdiff_singleton_eq_erase]

lemma single_kernel (hr : 5 ≤ r) (odd : r%2=1) (h : 4 ≤ r) (j : Fin r) :
    (single h j).toMul ∈ collective r h := by
  obtain ⟨p,m,a,_,e⟩ := single_profile h j
  rw [←e]
  exact Subgroup.mem_iSup_of_mem p (point_in_kernel hr h m (by rw [a,card_univ,Fintype.card_fin];exact odd))

lemma single_move (hr : 5 ≤ r) (odd : r%2=1) (h : 4 ≤ r)
    (S : SetOf r) (z : ∑ j ∈ S, single h j = 0) (σ : Equiv.Perm (Fin r)) :
    ∑ j ∈ S, single h (σ j) = 0 := by
  have g : Match σ univ univ :=
    ⟨fun _ _ => mem_univ _,fun _ _ _ _ a => σ.injective a,
      fun j _ => ⟨_,mem_univ _,σ.apply_symm_apply j⟩⟩
  let p := slots (x ∘ σ) ∅ ∅
  have h' : 2 ≤ r := by omega
  have L (j : Fin r) :
      Along (law r) (evaluate r h') p h' (single h j) (single h (σ j)) := by
    have k := along_vertex (law r) (evaluate r h') (x ∘ σ) hr odd
      (Subset.refl (∅ : SetOf r)) j (by simp [rest]) (by simp;omega)
    simp only [rest,sdiff_empty,mem_univ,if_true,card_empty,Nat.add_zero,toList_empty,List.map_nil] at k
    have t := (g.erase (mem_univ j)).perm.map x
    have eq : vertex (law r) (evaluate r h') (x ∘ σ) [] univ j = single h (σ j) := by
      unfold vertex single
      rw [←List.map_map]
      exact point_order _ _ (.refl _) t
        (by simp only [List.length_cons,List.length_nil,List.length_map,length_toList,
          card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega)
        (by simp only [List.length_cons,List.length_nil,List.length_map,length_toList,
          card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega)
    rw [eq] at k
    exact k
  exact (Along.sum S _ _ (fun j _ => L j)).zero_of_zero hr z

lemma kernel_card (hr : 5 ≤ r) (lo : r < i+1) (hi : i+1<3*r) (h : 4 ≤ i)
    (eq : full r i=2^row r (i+1)) :
    Nat.card (collective r h) = 2^Polar.aggregate r (i+1) Polar.hidden := by
  rw [path_formula hr h,row_split (by omega),pow_add,pow_add,←prod_pow_eq_pow_sum] at eq
  have a : (∏ p ∈ bounded r i, viewSize h p) = ∏ p ∈ bounded r i, 2^atProfile detected p :=
    prod_congr rfl (fun p hp => repeated_exact hr lo hi h p ((in_bounded p).mp hp))
  rw [a] at eq
  exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.eq_of_mul_eq_mul_left (by positivity) eq)

end
end Br4.Face

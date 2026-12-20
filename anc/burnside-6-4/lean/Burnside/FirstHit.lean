import Burnside.Detected
import Burnside.FirstRows

namespace Burnside.Model
open Binary Cubic Subgroup
attribute [local irreducible] Binary.bit topBit

variable {a : ModelData} [Correct a] [Stable a] {z : State}

lemma square_seen (a : ModelData) [Correct a] [Stable a] (c : Letter) :
    x c * x c ∈ seen a 1 := by
  change (∀ i, (realize a (x c * x c)).m i ∈ (filtration a).J 1) ∧
    inc (rep a) (realize a (x c * x c)).g ∈ (filtration a).J 2
  rw [map_mul,gen_image]
  have hd := X_degree a c
  constructor
  · intro i
    rw [Aff.mul_m,show (letter a c).g = xs a c from rfl,rep_x,mul_add,mul_one,add_comm,
      ←add_assoc,CharTwo.add_self_eq_zero,zero_add]
    exact (filtration a).left hd _
  · rw [Aff.mul_g,show (letter a c).g = xs a c from rfl,←pow_two,inc_sq,inc_x,pow_two]
    exact (filtration a).mul hd hd

lemma first_exact (a : ModelData) [Correct a] [Stable a] (c : Letter) :
    Exact (single a c) (realize a (x c)) := by
  have h := (exact_one a).plus c
  rw [one_mul,←gen_image] at h
  exact h

lemma two_exact (a : ModelData) [Correct a] [Stable a] (i j : Letter) :
    Exact (pairState a i j) (realize a (bracket (x i) (x j))) := by
  rw [br_map,gen_image,gen_image]
  have h := ((((exact_one a).minus i).minus j).plus i).plus j
  rw [one_mul] at h
  exact h

lemma one_block (a : ModelData) : block (firstRows a) 0 1 = listOne a := by
  unfold block
  rw [show List.range (1-0)=[0] from rfl,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (listOne a).toArray.toList = _
  simp

lemma two_block (a : ModelData) : block (firstRows a) 1 2 = listTwo a := by
  unfold block
  rw [show List.range (2-1)=[0] from rfl,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (listTwo a).toArray.toList = _
  simp

lemma three_block (a : ModelData) : block (firstRows a) 2 3 = listThree a := by
  unfold block
  rw [show List.range (3-2)=[0] from rfl,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (listThree a).toArray.toList = _
  simp

lemma early (a : ModelData) [Correct a] [Stable a] {k : Nat} (hk : k ≤ 2) :
    2^rank (firstRows a) k (k+1) ≤ (seen a (k+1)).relIndex (seen a k) := by
  have le : k+1 ≤ k+(k+1) := by omega
  let f := detect a k (k+1) le
  letI : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  apply le_trans _ (detect_bound a le)
  apply rank_lower
  intro z hz
  interval_cases k
  · rw [one_block] at hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact detect_hit le (in_seen a 0 (all_zero (x i))) (fun j =>
      Close.of_eq _ ((first_exact a i).trans j))
  · rw [two_block] at hz
    rcases List.mem_append.mp hz with t|t
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp t
      have h := (first_exact a i).plus i
      rw [←gen_image,←map_mul] at h
      exact detect_hit le (square_seen a i) (fun j => Close.of_eq _ (h.trans j))
    · obtain ⟨i,_,m⟩ := List.mem_flatMap.mp t
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
      exact detect_hit le (in_seen a 1 (br_base (x i) (x j)))
        (fun t => Close.of_eq _ ((two_exact a i j).trans t))
  · rw [three_block] at hz
    obtain ⟨i,_,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨j,_,t⟩ := List.mem_flatMap.mp m
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp t
    exact detect_genuine le (by decide) (by decide) (Genuine.first a i j k)

end Burnside.Model

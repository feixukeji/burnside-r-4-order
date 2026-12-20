import Burnside.Children
import Burnside.Rank

namespace Burnside.Model
open Binary Subgroup
attribute [local irreducible] Binary.bit topBit

lemma pack_same {v w : Letter → Nat} {lo b : Nat}
    (h : ∀ i, v i >>> cap b = w i >>> cap b) : pack lo b v = pack lo b w := by
  unfold pack
  simp_rw [h]

lemma pack_zero (lo b : Nat) : pack lo b (fun _ => 0) = 0 := by
  unfold pack
  generalize alphabet = l
  induction l with
  | nil => rfl
  | cons x t ih => simpa only [List.foldl_cons,Nat.zero_shiftRight,Nat.zero_shiftLeft,Nat.xor_zero] using ih

lemma pack_xor (lo b : Nat) (v w : Letter → Nat) :
    pack lo b (fun i => v i ^^^ w i) = pack lo b v ^^^ pack lo b w := by
  let e := fun (m : Letter → Nat) (x : Nat) (i : Letter) =>
    x ^^^ ((m i >>> cap b) <<< (i.val*(cap lo-cap b)))
  have aux (l : List Letter) (x y : Nat) :
      l.foldl (e (fun i => v i ^^^ w i)) (x ^^^ y) =
        l.foldl (e v) x ^^^ l.foldl (e w) y := by
    induction l generalizing x y with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldl_cons,List.foldl_cons,List.foldl_cons,← ih]
      dsimp only [e]
      rw [Nat.shiftRight_xor_distrib,Nat.shiftLeft_xor_distrib,Nat.xor_assoc,
        Nat.xor_assoc x,←Nat.xor_assoc y,Nat.xor_comm y, Nat.xor_assoc]
  exact aux alphabet 0 0

variable {a : ModelData} [Correct a] [Stable a] {lo b : Nat}

def reading (a : ModelData) [Correct a] [Stable a] (lo b : Nat) (hb : b ≤ lo+(lo+1)) :
    ↥(L (B 6) lo) →* XorRow where
  toFun y := ⟨pack lo b (fun i => ((realize a y.val).m i).val)⟩
  map_one' := by
    apply XorRow.ext
    simp only [Subgroup.coe_one,map_one,Aff.one_m,V.zero,pack_zero,XorRow.one]
  map_mul' := by
    intro u v
    apply XorRow.ext
    simp only [XorRow.mul,Subgroup.coe_mul,map_mul]
    rw [← pack_xor]
    apply pack_same
    intro i
    have mem := Aff.translation_sub (checks a).toConditions.ideal
      (map_L (realize a) u.property) (map_L (realize a) v.property) hb i
    rw [filtered,CharTwo.sub_eq_add,V.add,V.add] at mem
    exact same.mpr mem

lemma reading_ker (a : ModelData) [Correct a] [Stable a] (hb : b ≤ lo+(lo+1)) :
    (L (B 6) b).subgroupOf (L (B 6) lo) ≤ (reading a lo b hb).ker := by
  intro v hv
  rw [MonoidHom.mem_ker]
  apply XorRow.ext
  change pack lo b (fun i => ((realize a v.val).m i).val) = 0
  rw [← pack_zero lo b]
  apply pack_same
  intro i
  have h := Aff.translation_lower (checks a).toConditions.ideal
    (map_L (realize a) (show v.val ∈ L (B 6) b from hv)) i
  rw [Nat.zero_shiftRight,Nat.shiftRight_eq_div_pow]
  have e := filtered.mp h
  rw [bit] at e
  exact Nat.div_eq_of_lt e

lemma range_bound {G : Type*} [Group G] [Finite G]
    (f : ↥(L G lo) →* XorRow) (h : (L G b).subgroupOf (L G lo) ≤ f.ker) :
    Nat.card f.range ≤ (L G b).relIndex (L G lo) := by
  have g : (L G b).subgroupOf (L G lo) ≤ f.rangeRestrict.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    exact Subtype.ext (MonoidHom.mem_ker.mp (h hx))
  unfold relIndex
  rw [index_eq_card]
  apply Nat.card_le_card_of_surjective (QuotientGroup.lift _ f.rangeRestrict g)
  intro y
  obtain ⟨x,hx⟩ := f.rangeRestrict_surjective y
  exact ⟨x,hx⟩

def Allowed (lo b : Nat) :=
  2 ≤ lo ∧ b ≤ 16 ∧ b ≤ lo+(lo+1) ∧
  ∀ i, lo < i → i ≤ b → b ≤ i + precision i

attribute [local irreducible] build rank pack
lemma block_lower (a : ModelData) [Correct a] [Stable a] (l : Offers) (h : Allowed lo b) :
    2 ^ rank (build a l 13) lo b ≤ (L (B 6) b).relIndex (L (B 6) lo) := by
  obtain ⟨hl,hb,lt,prec⟩ := h
  let f := reading a lo b lt
  apply le_trans _ (range_bound f (reading_ker _ lt))
  letI : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  apply rank_lower
  intro z hz
  obtain ⟨j,hj,hjz⟩ := List.mem_flatMap.mp hz
  have hj' := List.mem_range.mp hj
  have hm : z ∈ stage (build a l 13) (lo+1+j) := by simpa using hjz
  obtain ⟨u,hu,e⟩ := valid_build a l 13 (lo+1+j) (by omega) (by omega) z hm
  refine ⟨⟨u,down hu (by omega)⟩,XorRow.ext ?_⟩
  change pack lo b (fun i => ((realize a u).m i).val) = pack lo b z.m
  apply pack_same
  intro i
  exact Eq.symm ((e.m i).down (prec _ (by omega) (by omega)))

end Burnside.Model

import Burnside.Count

/-! A second series detecting the size of the affine image. It contains
the representation kernel at every stage. -/
namespace Burnside.Model
open Binary Cubic Subgroup
attribute [local irreducible] Binary.bit topBit

variable {a : ModelData} [Correct a] [Stable a] {lo b : Nat}

def seen (a : ModelData) [Correct a] [Stable a] (i : Nat) : Subgroup (B 6) where
  carrier := {u | (∀ j, (realize a u).m j ∈ (filtration a).J i) ∧
    inc (rep a) (realize a u).g ∈ (filtration a).J (i+1)}
  one_mem' := by simp [inc,CharTwo.add_self_eq_zero]
  inv_mem' := by
    rintro x ⟨m,h⟩
    rw [Set.mem_setOf_eq,map_inv]
    constructor
    · intro j;rw [Aff.inv_m];exact (filtration a).right ((filtration a).J i |>.neg_mem (m j)) _
    · rw [Aff.inv_g,inv_inc]
      exact (filtration a).left h _
  mul_mem' := by
    rintro x y ⟨mx,hx⟩ ⟨my,hy⟩
    rw [Set.mem_setOf_eq,map_mul]
    constructor
    · intro j;rw [Aff.mul_m];exact ((filtration a).J i).add_mem ((filtration a).right (mx j) _) (my j)
    · rw [Aff.mul_g,inc_mul]
      exact ((filtration a).J (i+1)).add_mem
        (((filtration a).J (i+1)).add_mem ((filtration a).right hx _) hx) hy

lemma seen_le (a : ModelData) [Correct a] [Stable a] (h : lo ≤ b) : seen a b ≤ seen a lo :=
  fun _ hu => ⟨fun j => (filtration a).down h (hu.1 j),
    (filtration a).down (Nat.succ_le_succ h) hu.2⟩

lemma in_seen (a : ModelData) [Correct a] [Stable a] (i : Nat) : L (B 6) i ≤ seen a i :=
  fun _ hu => ⟨Aff.translation_lower (checks a).toConditions.ideal (map_L _ hu),
    Aff.actor_lower (checks a).toConditions.ideal (map_L _ hu)⟩

lemma ker_le_seen (a : ModelData) [Correct a] [Stable a] (i : Nat) : (realize a).ker ≤ seen a i := by
  intro u hu
  change (∀ j, (realize a u).m j ∈ (filtration a).J i) ∧
    inc (rep a) (realize a u).g ∈ (filtration a).J (i+1)
  simp [MonoidHom.mem_ker.mp hu,inc,CharTwo.add_self_eq_zero]

def detect (a : ModelData) [Correct a] [Stable a] (lo b : Nat) (hb : b ≤ lo+(lo+1)) :
    ↥(seen a lo) →* XorRow where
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
    have h : ((realize a u.val)*(realize a v.val)).m i -
        ((realize a u.val).m i + (realize a v.val).m i) ∈ (filtration a).J b := by
      rw [Aff.mul_m,add_sub_add_right_eq_sub,CharTwo.sub_eq_add]
      have e := (filtration a).times (u.property.1 i) v.property.2 hb
      rw [inc,mul_add,mul_one] at e
      exact e
    rw [filtered,CharTwo.sub_eq_add,V.add,V.add] at h
    exact same.mpr h

lemma detect_bound (a : ModelData) [Correct a] [Stable a] (hb : b ≤ lo+(lo+1)) :
    Nat.card (detect a lo b hb).range ≤ (seen a b).relIndex (seen a lo) := by
  rw [← index_ker,relIndex]
  apply index_antitone
  intro v hv
  change v.val ∈ seen a b at hv
  rw [MonoidHom.mem_ker]
  apply XorRow.ext
  change pack lo b (fun i => ((realize a v.val).m i).val) = 0
  rw [← pack_zero lo b]
  apply pack_same
  intro i
  have h := filtered.mp (hv.1 i)
  rw [bit] at h
  rw [Nat.zero_shiftRight,Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt h

lemma detect_hit (hb : b ≤ lo+(lo+1)) {z : State} {u : B 6} (hu : u ∈ seen a lo)
    (h : ∀ i, Close b (z.m i) ((realize a u).m i)) :
    XorRow.mk (pack lo b z.m) ∈ (detect a lo b hb).range := by
  refine ⟨⟨u,hu⟩,XorRow.ext ?_⟩
  exact pack_same (v:=fun i => ((realize a u).m i).val) (w:=z.m) (fun i => Eq.symm (h i))

lemma detect_genuine (hb : b ≤ lo+(lo+1)) {n : ℕ} (le : lo < n)
    (prec : b ≤ n+precision n) {z : State} (e : Genuine a n z) :
    XorRow.mk (pack lo b z.m) ∈ (detect a lo b hb).range := by
  obtain ⟨u,hu,h⟩ := e
  exact detect_hit hb (in_seen a lo (down hu (by omega))) (fun i => (h.m i).down prec)

lemma seen_bound (a : ModelData) [Correct a] [Stable a] (l : Offers) (h : Allowed lo b) :
    2 ^ rank (build a l 13) lo b ≤ (seen a b).relIndex (seen a lo) := by
  obtain ⟨hl,hb,lt,prec⟩ := h
  let f := detect a lo b lt
  letI : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  apply le_trans _ (detect_bound a lt)
  apply rank_lower
  intro z hz
  obtain ⟨j,hj,hjz⟩ := List.mem_flatMap.mp hz
  have hj' := List.mem_range.mp hj
  have hm : z ∈ stage (build a l 13) (lo+1+j) := by simpa using hjz
  exact detect_genuine lt (n:=lo+1+j) (by omega) (prec _ (by omega) (by omega))
    (valid_build a l 13 _ (by omega) (by omega) z hm)

end Burnside.Model

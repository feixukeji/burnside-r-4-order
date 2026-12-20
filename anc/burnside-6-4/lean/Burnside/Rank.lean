import Burnside.BitLinear
import Burnside.Replay

/-! The dimension is a lower bound. Only the nonzero pivots with
the recorded leading bits contribute, regardless of the pivot history. -/
namespace Burnside.Model
open Binary Subgroup

variable {S : Subgroup XorRow} {p : Vec}

def Inside (S : Subgroup XorRow) (p : Vec) := ∀ i, XorRow.mk (get p i) ∈ S

lemma inside_empty (S : Subgroup XorRow) (n : Nat) : Inside S (empty n).piv := by
  intro i
  simp only [empty,Binary.get,Array.getD_eq_getD_getElem?,Array.getElem?_replicate]
  split <;> exact S.one_mem

lemma inside_reduce (h : Inside S p) {n v : Nat} (hv : XorRow.mk v ∈ S) :
    XorRow.mk (reduce p n v) ∈ S := by
  induction n generalizing v with
  | zero => exact hv
  | succ n ih =>
    rw [reduce]
    split
    · exact S.one_mem
    · dsimp only
      split
      · exact hv
      · exact ih (S.mul_mem hv (h _))

lemma inside_add {z : System} (h : Inside S z.piv) {v : Nat} (hv : XorRow.mk v ∈ S) :
    Inside S (addRow z v).piv := by
  unfold addRow
  dsimp only
  split
  · exact h
  intro i
  simp only [Binary.get,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds]
  split
  · split
    · exact inside_reduce h hv
    · exact S.one_mem
  · simpa only [Binary.get,Array.getD_eq_getD_getElem?] using h i

lemma inside_rows (lo b n : Nat) (l : List State)
    (hit : ∀ z ∈ l, XorRow.mk (pack lo b z.m) ∈ S) :
    Inside S (l.foldl (fun s z => addRow s (pack lo b z.m)) (empty n)).piv := by
  suffices h : ∀ s, Inside S s.piv →
      Inside S (l.foldl (fun t z => addRow t (pack lo b z.m)) s).piv from
    h _ (inside_empty _ _)
  induction l with
  | nil => exact fun _ hs => hs
  | cons z l ih =>
    intro s hs
    apply ih (fun w hw => hit w (by simp [hw]))
    exact inside_add hs (hit _ (by simp))

lemma high_bit {x v i : Nat} (hx : x < bit i) (hv : v ≠ 0) (hi : v.log2 = i) :
    bit i ≤ x ^^^ v := by
  by_contra! h
  have h' := Nat.xor_lt_two_pow hx h
  rw [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at h'
  exact Nat.not_lt_of_ge ((Nat.log2_eq_iff hv).mp hi).1 h'

lemma double (ok : Inside S p) (n : Nat) :
    ∃ l : Finset Nat, l.card = 2^dimension p n ∧
      ∀ i ∈ l, i < bit n ∧ XorRow.mk i ∈ S := by
  induction n with
  | zero =>
    refine ⟨{0},rfl,?_⟩
    intro i hi
    rw [Finset.mem_singleton.mp hi]
    exact ⟨bit_pos _,S.one_mem⟩
  | succ n ih =>
    obtain ⟨l,sz,mem⟩ := ih
    by_cases hz : leading p n = true
    · have e := hz
      simp only [leading,Bool.and_eq_true_iff,bne_iff_ne,beq_iff_eq] at e
      let f := fun i => i ^^^ get p n
      have inj : Function.Injective f := by
        intro i j he
        have g := congrArg f he
        simpa only [f,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using g
      have dis : Disjoint l (l.image f) := by
        rw [Finset.disjoint_left]
        intro i hi him
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp him
        exact Nat.not_lt_of_ge (high_bit (mem _ hj).1 e.1 e.2) (mem _ hi).1
      refine ⟨l ∪ l.image f,?_,?_⟩
      · rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ inj,sz]
        simp [dimension,List.range_succ,hz,pow_succ,Nat.mul_two]
      · intro i hi
        rcases Finset.mem_union.mp hi with h|h
        · exact ⟨(mem i h).1.trans (bit_strict (Nat.lt_succ_self _)),(mem i h).2⟩
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        exact ⟨Nat.xor_lt_two_pow ((mem _ hj).1.trans (bit_strict (Nat.lt_succ_self _)))
          ((Nat.log2_eq_iff e.1).mp e.2).2,S.mul_mem (mem _ hj).2 (ok _)⟩
    · refine ⟨l,?_,fun j hj =>
        ⟨(mem _ hj).1.trans (bit_strict (Nat.lt_succ_self _)),(mem _ hj).2⟩⟩
      simpa [dimension,List.range_succ,hz] using sz

theorem rank_lower [Finite S] {lo b : Nat} {h : History}
    (hit : ∀ z ∈ block h lo b, XorRow.mk (pack lo b z.m) ∈ S) :
    2 ^ rank h lo b ≤ Nat.card S := by
  let n := 6*(cap lo-cap b)
  obtain ⟨l,sz,mem⟩ := double (inside_rows lo b n _ hit) n
  let f : ↥l → S := fun x => ⟨⟨x.val⟩,(mem x x.property).2⟩
  have inj : Function.Injective f := fun x y e =>
    Subtype.ext (congrArg (fun v : S => v.val.val) e)
  have bound := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,sz] at bound
  exact bound

end Burnside.Model

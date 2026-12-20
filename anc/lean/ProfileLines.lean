import ProfileUpper

/-! All even profiles attain their predicted ranks. Each odd profile has at most one nonzero element invisible on paths. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

variable {p : Profile s i} (hs : 5≤s) (lo : s < i+1) (hi : i+1<3*s) (h : 4≤ i)

lemma card_remainder (h : 4≤ i) (p : Profile s i) :
    Nat.card (remainder h p) ≤ 1 ↔ remainder h p=⊥ :=
  (show Nat.card (remainder h p) ≤ 1 ↔ Nat.card (remainder h p)=1 from
    ⟨fun k => le_antisymm k Nat.card_pos,fun k => k.le⟩).trans Subgroup.card_eq_one

lemma view_le (h : 4≤ i) (p : Profile s i) : viewSize h p ≤ Nat.card (profile p) := by
  rw [line_size h];exact Nat.le_mul_of_pos_right _ Nat.card_pos

include hs lo hi in
theorem remainder_bound (h : 4≤ i) (a : admissible p) :
    Nat.card (remainder h p) ≤ 2^((ordinary p).card%2) := by
  have k := profile_bound hs lo hi a
  rw [line_size h,det_capacity lo hi a,pow_add] at k
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ (detected_lower h p a)).trans k)
    (by positivity)

include hs lo hi in
theorem line_bound (h : 4≤ i) (p : Profile s i) : Nat.card (remainder h p) ≤ 2 := by
  by_cases k : admissible p
  · exact (remainder_bound hs lo hi h k).trans
      (show 2^((ordinary p).card%2) ≤ 2^1 from Nat.pow_le_pow_right (by decide) (by omega))
  rw [remainder,bad_zero p k,bot_inf_eq,Subgroup.card_bot];decide

include hs lo hi in
theorem even_injective (h : 4≤ i) (a : admissible p) (e : (ordinary p).card%2=0) :
    remainder h p=⊥ := by
  refine (card_remainder _ _).mp ?_
  simpa [e] using remainder_bound hs lo hi h a

include hs lo hi in
theorem even_exact (h : 4≤ i) (a : admissible p) (e : (ordinary p).card%2=0) :
    Nat.card (profile p) = 2^atProfile detected p ∧ viewSize h p = 2^atProfile detected p := by
  have k := profile_bound hs lo hi a
  rw [det_capacity lo hi a,e,add_zero] at k
  have m := detected_lower h p a
  exact ⟨le_antisymm k (m.trans (view_le h _)),le_antisymm ((view_le h _).trans k) m⟩

include hs lo hi in
theorem odd_full (h : 4≤ i) (a : admissible p) (n : remainder h p ≠ ⊥) :
    (ordinary p).card%2=1 ∧ Nat.card (remainder h p)=2 ∧
    viewSize h p=2^atProfile detected p ∧ Nat.card (profile p) = 2^capacity (ordinary p).card := by
  have m := line_bound hs lo hi h p
  have b := mt (card_remainder h p).mp n
  have c : Nat.card (remainder h p)=2 := by omega
  have o : (ordinary p).card%2=1 := by
    have := mt (even_injective hs lo hi h a) n;omega
  have k := profile_bound hs lo hi a
  rw [line_size h,c,det_capacity lo hi a,o,pow_succ] at k
  have z := detected_lower h p a
  have e : viewSize h p=2^atProfile detected p := by omega
  exact ⟨o,c,e,by rw [line_size h,c,e,det_capacity lo hi a,o,pow_succ]⟩

lemma same_nonzero {T : Type} [Group T] {H : Subgroup T} [Finite H]
    (b : Nat.card H≤2) {x y : T} (m : x∈H) (n : y∈H) (r : x≠1) (t : y≠1) : x=y := by
  classical
  letI := Fintype.ofFinite H
  let u : H := ⟨x,m⟩
  let v : H := ⟨y,n⟩
  by_contra e
  have a : u ≠ 1 := fun g => r (congrArg Subtype.val g)
  have c : v ≠ 1 := fun g => t (congrArg Subtype.val g)
  have d : u ≠ v := fun g => e (congrArg Subtype.val g)
  have k := card_le_univ ({u,v,1} : Finset H)
  rw [Nat.card_eq_fintype_card] at b
  simp [a,c,d] at k;omega

end
end Br4.Polar

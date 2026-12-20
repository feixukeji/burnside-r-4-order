import FaceLaws

/-! All-rank order and layer reduction solely to the face equations and the separating tests on their proposed generators. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

open Subgroup

def separatePoints (s : ℕ) (h : 4≤ i) :=
  ∀ p : Chosen s i, ∃ ψ : Space s i →* Multiplicative F,
    ∀ q : Chosen s i, (ψ (basisValue h q)).toAdd=if q=p then 1 else 0

theorem basis_card (lo : s < i+1) (h : 4≤ i) (b : separatePoints s h) :
    Nat.card (candidateSpan s h) = 2^aggregate s (i+1) hidden := by
  choose ψ k using b
  have d (q : Chosen s i) : collect ψ (basisValue h q) = unitVector (m:=2) q := by
    funext p
    apply Multiplicative.toAdd.injective
    rw [show collect ψ (basisValue h q) p = ψ p (basisValue h q) from rfl,k,unitVector]
    split <;> rfl
  rw [candidateSpan,separated_card _ (fun q => by rw [pow_two,result_two]) (collect ψ) d,
    Nat.card_eq_fintype_card,Fintype.card_coe,chosen_card lo]

theorem collective_eq (hs : 5≤s) (lo : s < i+1) (hi : i+1<3*s)
    (h : 4≤ i) (r : faceRule s h) : collective s h=candidateSpan s h := by
  refine le_antisymm (iSup_le ?_) (candidate_sub hs h)
  intro p
  change remainder h p ≤ _
  by_cases a : admissible p
  · by_cases o : (ordinary p).card%2=0
    · rw [even_injective hs lo hi h a o];exact bot_le
    have odd : (ordinary p).card%2=1 := by omega
    intro v m
    rcases (point_generates hs lo hi h a odd).mp m with rfl|rfl
    · exact one_mem _
    exact faces_span h r (doubles_sub p) odd (profile_degree a)
  rw [remainder,bad_zero p a,bot_inf_eq];exact bot_le

theorem row_from_points (hs : 5≤s) (lo : s < i+1) (hi : i+1<3*s)
    (h : 4≤ i) (r : faceRule s h) (b : separatePoints s h) :
    full s i = 2^row s (i+1) :=
  path_exact hs h (repeated_exact hs lo hi h)
    (by rw [collective_eq hs lo hi h r,basis_card lo h b])

structure Points (r : ℕ) : Prop where
  faces : ∀ s, 7≤s → s≤r → ∀ i, 8≤ i → s < i+1 → i+1<3*s → ∀ h : 4≤ i, faceRule s h
  tests : ∀ s, 7≤s → s≤r → ∀ i, 8≤ i → s < i+1 → i+1<3*s → ∀ h : 4≤ i, separatePoints s h

lemma Points.row {r : ℕ} (k : Points r) (hs : 7≤s) (hr : s≤r)
    {n : ℕ} (hn : 9≤n) (lo : s<n) (hi : n≤3*s-1) : full s (n-1)=2^Br4.row s n := by
  cases n with
  | zero => contradiction
  | succ i =>
    have g : 4≤ i := by omega
    exact row_from_points (by omega) lo (by omega) g
      (k.faces s hs hr i (by omega) lo (by omega) g) (k.tests s hs hr i (by omega) lo (by omega) g)

theorem Points.bounds {r : ℕ} (k : Points r) : RepeatedBounds r :=
  ⟨fun _ hs hr _ hn lo hi => (k.row hs hr hn lo hi).le,
    fun _ hs hr _ hn lo hi => (k.row hs hr hn lo (by omega)).ge⟩

theorem Points.order {r : ℕ} (k : Points r) :
    Nat.card (B r) = 2^exponent r ∧ (exponent r : ℝ) = closed r :=
  order_from_repetitions k.bounds

end
end Br4.Polar

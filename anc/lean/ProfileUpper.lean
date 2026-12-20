import ProfileWord
import VisibleRanks

/-! Profile-wise upper bounds in the actual free Burnside group after dividing by the Engel part. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

lemma ordinary_bound (p : Profile s i) : (ordinary p).card ≤ s := by simpa using card_le_univ (ordinary p)

theorem profile_dimension (hs : 5≤s) (lo : s < i+1) (hi : i+1<3*s)
    {p : Profile s i} (a : admissible p) :
    Module.finrank F (lin (profile p)) ≤ capacity (ordinary p).card := by
  haveI : Module.Finite F (Result s i) := Module.Finite.of_finite
  have hn : 2≤ i := by omega
  have d := profile_degree a
  have m := ordinary_bound p
  have k := card_le_card (doubles_sub p)
  have t : (source (univ \ ordinary p)).length=s-(ordinary p).card := by
    rw [source_len,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have b : (source (doubles p)).length+(source (ordinary p \ doubles p)).length =
      (ordinary p).card := by rw [source_len,source_len,card_sdiff_of_subset (doubles_sub p)];omega
  have f : (source (doubles p)).length=(doubles p).card := source_len _
  rw [raw_profile hn a]
  generalize source (univ \ ordinary p) = K at t ⊢
  generalize source (doubles p) = D at b f ⊢
  generalize source (ordinary p \ doubles p) = R at b ⊢
  rw [←b]
  cases K with
  | nil =>
    rw [List.length_nil] at t
    cases D with
    | nil => rw [List.length_nil] at f;omega
    | cons x D =>
      rw [List.length_cons] at b ⊢
      rw [capacity,if_neg (by omega),show D.length+1+R.length=D.length+R.length+1 by omega]
      exact Fold.no_triples_bound _ _ _ _ _ (by omega)
  | cons x K => exact Fold.any_triples_bound _ _ _ _ _ (by omega) (by simp) (by omega)

theorem profile_bound (hs : 5≤s) (lo : s < i+1) (hi : i+1<3*s)
    {p : Profile s i} (a : admissible p) :
    Nat.card (profile p) ≤ 2^capacity (ordinary p).card := by
  rw [card_lin]
  exact Nat.pow_le_pow_right (by decide) (profile_dimension hs lo hi a)

def remainder (h : 4 ≤ i) (p : Profile s i) := profile p ⊓ (inspect h p).ker

lemma line_size (h : 4 ≤ i) (p : Profile s i) :
    Nat.card (profile p) = viewSize h p * Nat.card (remainder h p) := by
  rw [viewSize,remainder]
  rw [mul_comm,inf_comm,Plane.rank_null]

lemma det_capacity (lo : s < i+1) (hi : i+1<3*s) {p : Profile s i} (a : admissible p) :
    capacity (ordinary p).card =
      atProfile detected p + (ordinary p).card%2 := by
  have d := profile_degree a
  have m := ordinary_bound p
  have k := card_le_card (doubles_sub p)
  rw [capacity,atProfile,detected,Br4.b]
  unfold extraVisible
  split_ifs <;> omega

end
end Br4.Polar

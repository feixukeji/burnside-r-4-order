import FormPost

/-! The intrinsic vector of an odd profile and its sharp bound after arbitrary linear projection that kills it. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

variable {p : Profile s i}

def keyAt (h : 2≤ i) (K D R : Labels s) :=
  Fold.key (law s) (evaluate s h) (source K) (source D) (source R)

def pointAt (h : 2≤ i) (p : Profile s i) :=
  keyAt h (univ \ ordinary p) (doubles p) (ordinary p \ doubles p)

lemma list_sizes (p : Profile s i) :
    (source (univ \ ordinary p)).length=s-(ordinary p).card ∧
    (source (doubles p)).length+(source (ordinary p \ doubles p)).length=(ordinary p).card := by
  have k := card_le_card (doubles_sub p)
  rw [source_len,source_len,source_len,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin,card_sdiff_of_subset (doubles_sub p)]
  omega

lemma point_mem (hs : 5≤s) (h : 2≤ i) (a : admissible p) (odd : (ordinary p).card%2=1) :
    pointAt h p ∈ lin (profile p) := by
  rw [raw_profile h a]
  have r := list_sizes p
  exact Fold.key_member _ _ _ _ _ (by rw [r.1,r.2];omega) (by rw [r.2];exact odd)

theorem map_profile_bound (hs : 5≤s) (lo : s < i+1) (h : 2≤ i)
    (a : admissible p) (odd : (ordinary p).card%2=1)
    {C : Type} [AddCommGroup C] [Module F C] [Module.Finite F C] (T : Result s i →ₗ[F] C)
    (zero : T (pointAt h p)=0) :
    Module.finrank F ↥((lin (profile p)).map T) ≤ b (ordinary p).card := by
  have r := list_sizes p
  have d := profile_degree a
  have ord := ordinary_bound p
  have non : source (univ \ ordinary p)++source (doubles p) ≠ [] := by
    intro e
    have q := congrArg List.length e
    rw [List.length_append,r.1,source_len,List.length_nil] at q;omega
  have big : 5≤(source (doubles p)).length+(source (ordinary p \ doubles p)).length+
      (source (univ \ ordinary p)).length := by rw [r.1,r.2];omega
  rw [raw_profile h a,←Fold.after_family]
  have g := Fold.key_bound (law s) (Fold.after (evaluate s h) T) _ _ _ big
    (by rw [r.2];exact odd) non (by rw [Fold.after_key _ _ _ _ _ _ big (by rw [r.2];exact odd)];exact zero)
  rw [r.2] at g
  exact g

def scalar (f : Space s i →* Multiplicative F) : Result s i →ₗ[F] F where
  toFun v := (f v.toMul).toAdd
  map_add' a b := by rw [toMul_add,map_mul,toAdd_mul]
  map_smul' r v := by
    rcases LV.cases₂ r with rfl|rfl <;> simp

end
end Br4.Polar

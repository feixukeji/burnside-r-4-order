import FourBound

/-! A bijection between surviving multiplicity profiles and pairs
D ⊆ M of subsets of the support. Its weight is 3(s−m)+m+d. -/
namespace Br4.Polar
open Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 900000

abbrev Labels (s : ℕ) := Finset (Fin s)
abbrev Shape (s : ℕ) := Σ _ : Labels s, Labels s

def ordinary (p : Profile s i) := univ.filter fun j => p.val.count j < 3
def doubles (p : Profile s i) := univ.filter fun j => p.val.count j = 2
def shape (p : Profile s i) : Shape s := ⟨ordinary p,doubles p⟩
def layerShapes (s i : ℕ) :=
  ((univ : Labels s).powerset.sigma fun M => M.powerset).filter
    (fun c => i+1 = 3*(s-c.1.card)+c.1.card+c.2.card)

instance decideAdmissible : DecidablePred (admissible (s:=s) (i:=i)) :=
  fun _ => inferInstanceAs (Decidable (∀ _ : Fin s, _))

def bounded (s i : ℕ) := univ.filter (admissible (s:=s) (i:=i))
@[simp] lemma in_bounded (p : Profile s i) : p ∈ bounded s i ↔ admissible p :=
  by simp [bounded]

lemma shape_mem (c : Shape s) :
    c ∈ layerShapes s i ↔ c.2 ⊆ c.1 ∧ i+1=3*(s-c.1.card)+c.1.card+c.2.card := by
  simp [layerShapes]

def multiplicities (M D : Labels s) : Multiset (Fin s) :=
  univ.val + D.val + (univ \ M).val + (univ \ M).val

lemma multiplicity (M D : Labels s) (j : Fin s) :
    (multiplicities M D).count j = 1 + (if j ∈ D then 1 else 0) +
      (if j ∈ M then 0 else 2) := by
  have k (A : Labels s) : A.val.count j = if j ∈ A then 1 else 0 := by
    split
    · exact Multiset.count_eq_one_of_mem A.nodup ‹j ∈ A›
    · exact Multiset.count_eq_zero_of_notMem ‹j ∉ A›
  rw [multiplicities,Multiset.count_add,Multiset.count_add,Multiset.count_add,k,k,k]
  simp only [mem_univ,if_true,mem_sdiff,true_and]
  split_ifs <;> omega

lemma multiplicities_card (M D : Labels s) :
    (multiplicities M D).card = 3*(s-M.card)+M.card+D.card := by
  have u : M.card ≤ s := by simpa using card_le_univ M
  rw [multiplicities,Multiset.card_add,Multiset.card_add,Multiset.card_add,
    ←Finset.card_def,←Finset.card_def,←Finset.card_def,card_sdiff_of_subset (subset_univ M),
    card_univ,Fintype.card_fin]
  omega

lemma ordinary_iff (p : Profile s i) (j : Fin s) : j ∈ ordinary p ↔ p.val.count j < 3 :=
  by simp [ordinary]
lemma doubles_iff (p : Profile s i) (j : Fin s) : j ∈ doubles p ↔ p.val.count j = 2 :=
  by simp [doubles]

lemma doubles_sub (p : Profile s i) : doubles p ⊆ ordinary p := by
  intro j hj
  rw [ordinary_iff,(doubles_iff p _).mp hj];decide

lemma recover_profile {p : Profile s i} (h : admissible p) :
    multiplicities (ordinary p) (doubles p) = p.val := by
  rw [Multiset.ext]
  intro j
  have := h j
  have := supported p j
  simp only [multiplicity,ordinary_iff,doubles_iff]
  split_ifs <;> omega

lemma profile_degree {p : Profile s i} (h : admissible p) :
    i+1 = 3*(s-(ordinary p).card)+(ordinary p).card+(doubles p).card := by
  rw [←multiplicities_card,recover_profile h,card_profile]

lemma make_profile {M D : Labels s} (sub : D ⊆ M)
    (deg : i+1=3*(s-M.card)+M.card+D.card) :
    ∃ p : Profile s i, p ∈ bounded s i ∧ shape p = ⟨M,D⟩ := by
  let a := multiplicities M D
  have len : a.toList.length = i+1 := by rw [Multiset.length_toList,multiplicities_card,deg]
  obtain ⟨f,hf⟩ := marks_of_list _ len
  rw [Multiset.coe_toList] at hf
  have pos (j : Fin s) : j ∈ a := Multiset.count_pos.mp (by
    rw [multiplicity];omega)
  let p : Profile s i := ⟨a,mem_filter.mpr ⟨mem_image.mpr ⟨f,mem_univ _,hf⟩,pos⟩⟩
  have cnt (j : Fin s) : p.val.count j = 1 + (if j ∈ D then 1 else 0) +
      (if j ∈ M then 0 else 2) := multiplicity _ _ _
  refine ⟨p,in_bounded p |>.mpr ?_,?_⟩
  · intro j
    have z := @sub j
    rw [cnt]
    split_ifs <;> first | decide | tauto
  · have eq₁ : ordinary p = M := by
      ext j
      rw [ordinary_iff,cnt];split_ifs <;> simp_all
    have eq₂ : doubles p = D := by
      ext j
      have z := @sub j
      rw [doubles_iff,cnt];split_ifs <;> tauto
    rw [shape,eq₁,eq₂]

theorem reindex (s i : ℕ) (f : Labels s → Labels s → ℕ) :
    (∑ p ∈ bounded s i, f (ordinary p) (doubles p)) =
    ∑ z ∈ layerShapes s i, f z.1 z.2 := by
  apply sum_bij (fun p _ => shape p)
  · intro p hp
    exact (shape_mem _).mpr ⟨doubles_sub p,profile_degree ((in_bounded _).mp hp)⟩
  · intro p hp q hq eq
    apply Subtype.ext
    rw [←recover_profile ((in_bounded _).mp hp),←recover_profile ((in_bounded _).mp hq)]
    exact congrArg (fun c : Shape s => multiplicities c.1 c.2) eq
  · rintro ⟨M,D⟩ m
    obtain ⟨sub,deg⟩ := (shape_mem _).mp m
    obtain ⟨p,hp,e⟩ := make_profile sub deg
    exact ⟨p,hp,e⟩
  · intros;rfl

end
end Br4.Polar

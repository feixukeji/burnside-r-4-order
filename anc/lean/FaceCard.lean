import FaceSelection

/-! The cardinality of the candidate basis is exactly the hidden row sum at every weight strictly above support. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

lemma chosen_inner (lo : s < i+1) (M : Labels s) :
    (∑ D ∈ M.powerset, if i+1=3*(s-M.card)+M.card+D.card then
      (if Pick M D then 1 else 0) else 0) =
    ∑ d ∈ range (M.card+1), if i+1=3*(s-M.card)+M.card+d then hidden M.card d (s-M.card) else 0 := by
  rw [←sum_fiberwise_of_maps_to (g:=Finset.card) (t:=range (M.card+1))
    (s:=M.powerset) (fun _ h => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp h))))]
  apply sum_congr rfl
  intro d _
  have eq : M.powerset.filter (fun D => D.card=d) = M.powersetCard d := by ext;simp
  rw [eq]
  split
  · rename_i e
    have u : M.card≤s := by simpa using card_le_univ M
    rw [←chosen_by_size M d (by omega)]
    apply sum_congr rfl
    intro D m
    rw [if_pos (by rw [(mem_powersetCard.mp m).2];exact e)]
  rename_i e
  apply sum_eq_zero
  intro D m
  rw [if_neg (by rw [(mem_powersetCard.mp m).2];exact e)]

theorem chosen_card (lo : s < i+1) :
    (chosen s i).card=aggregate s (i+1) hidden := by
  have a := reindex s i (fun M D => if Pick M D then (1:ℕ) else 0)
  rw [layerShapes,sum_filter,sum_sigma] at a
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one] at a
  rw [chosen,a]
  let v := fun m => ∑ d ∈ range (m+1),
    if i+1=3*(s-m)+m+d then hidden m d (s-m) else 0
  refine Eq.trans (b:=∑ M ∈ (univ : Labels s).powerset, v M.card) ?_ ?_
  · apply sum_congr rfl
    exact fun M _ => chosen_inner lo M
  rw [by_size,card_univ,Fintype.card_fin]
  rfl

theorem no_full_double {p : Profile s i} (c : p∈chosen s i)
    (hs : 5≤s) : (doubles p).card < (ordinary p).card := by
  obtain ⟨_,d,h⟩ := (chosen_iff p).mp c
  rcases h with e|e
  · unfold exception at e;omega
  have g := card_le_card e
  rw [omitOne_card] at g;omega

lemma same_shape {p q : Profile s i} (a : admissible p) (b : admissible q)
    (m : ordinary p=ordinary q) (d : doubles p=doubles q) : p=q := by
  apply Subtype.ext
  rw [←recover_profile a,←recover_profile b,m,d]

end
end Br4.Polar

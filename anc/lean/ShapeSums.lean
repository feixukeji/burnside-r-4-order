import ProfileCount

/-! Counting the visible part and the *joint* kernel separately.
The latter is not a sum over individual multiplicity profiles. -/
namespace Br4.Polar
open Finset
variable {s i : ℕ}
set_option maxHeartbeats 1000000

lemma by_size (M : Labels s) (f : ℕ → ℕ) :
    (∑ D ∈ M.powerset, f D.card) = ∑ d ∈ range (M.card+1), M.card.choose d * f d := by
  rw [←sum_fiberwise_of_maps_to (g:=Finset.card) (t:=range (M.card+1))
    (s:=M.powerset) (fun _ h => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp h))))]
  apply sum_congr rfl
  intro d _
  have eq : M.powerset.filter (fun D => D.card=d) = M.powersetCard d := by ext;simp
  rw [eq]
  have z : (∑ D ∈ M.powersetCard d, f D.card) = ∑ _ ∈ M.powersetCard d, f d :=
    sum_congr rfl (fun _ h => congrArg f (mem_powersetCard.mp h).2)
  rw [z,sum_const,card_powersetCard,smul_eq_mul]

abbrev Contribution := ℕ → ℕ → ℕ → ℕ

def aggregate (s n : ℕ) (f : Contribution) :=
  ∑ m ∈ range (s+1), s.choose m * ∑ d ∈ range (m+1),
    if n=3*(s-m)+m+d then f m d (s-m) else 0

def timesChoices (f : Contribution) : Contribution := fun m d k => m.choose d * f m d k

def atProfile (f : Contribution) (p : Profile s i) :=
  f (ordinary p).card (doubles p).card (s-(ordinary p).card)

theorem grouped (s i : ℕ) (f : Contribution) :
    (∑ p ∈ bounded s i, atProfile f p) = aggregate s (i+1) (timesChoices f) := by
  let u := fun m d => if i+1=3*(s-m)+m+d then f m d (s-m) else 0
  let v := fun m : ℕ => ∑ d ∈ range (m+1), m.choose d * u m d
  have a := reindex s i (fun M D => f M.card D.card (s-M.card))
  rw [layerShapes,sum_filter,sum_sigma] at a
  refine a.trans ?_
  refine Eq.trans (b:=∑ M ∈ (univ : Labels s).powerset, v M.card) ?_ ?_
  · apply sum_congr rfl
    intro M _
    exact by_size M (u M.card)
  · rw [by_size,card_univ,Fintype.card_fin]
    simp only [aggregate,timesChoices,v,u,mul_ite,mul_zero]

def extraVisible (m d k : ℕ) : Prop := k+d ≠ 0 ∧ 4 ≤ m ∧ m % 2 = 0
instance (m d k : ℕ) : Decidable (extraVisible m d k) := by unfold extraVisible;infer_instance
def detected (m d k : ℕ) := b m + if extraVisible m d k then 1 else 0
def hidden (m d k : ℕ) := if extraVisible m d k then 0 else H m d k

lemma separate (m d k : ℕ) : piece m d k = timesChoices detected m d k + hidden m d k := by
  by_cases e : extraVisible m d k
  · have z : H m d k = m.choose d := by
      rw [H,if_neg e.1,if_neg (by have := e.2.1;omega),if_pos e.2]
    simp [piece,timesChoices,detected,hidden,e,z,mul_add]
  · simp [piece,timesChoices,detected,hidden,e]

lemma aggregate_add (s n : ℕ) (f g : Contribution) :
    aggregate s n (fun m d k => f m d k + g m d k) = aggregate s n f + aggregate s n g := by
  simp only [aggregate,←ite_add_zero,←sum_add_distrib,←mul_add]

theorem row_split (hs : 4 ≤ s) (i : ℕ) :
    row s (i+1) = Engel.count s i +
      ((∑ p ∈ bounded s i, atProfile detected p) + aggregate s (i+1) hidden) := by
  have eq : piece = (fun m d k => timesChoices detected m d k + hidden m d k) :=
    funext fun m => funext fun d => funext fun k => separate m d k
  rw [grouped,←aggregate_add,←eq,row,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega)]
  simp only [Engel.count,show (i+1=s+1)=(i=s) by simp,show (i+1=s+2)=(i=s+1) by simp]
  rfl

end Br4.Polar

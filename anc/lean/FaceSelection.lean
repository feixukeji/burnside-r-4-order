import ExactProfiles

/-! Index the proposed basis by the odd profiles omitting one fixed vertex. In the exceptional one-double case all vertices are retained. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

def exception (m d k : ℕ) : Prop := k=0 ∧ d=1 ∧ m%4=1
instance exceptionDec (m d k : ℕ) : Decidable (exception m d k) := by
  unfold exception;infer_instance

def omitOne (M : Labels s) := if h : M.Nonempty then M.erase (M.min' h) else ∅

lemma omitOne_sub (M : Labels s) : omitOne M ⊆ M := by
  rw [omitOne];split
  · exact erase_subset _ _
  exact empty_subset _

lemma omitOne_card (M : Labels s) : (omitOne M).card=M.card-1 := by
  rw [omitOne];split
  · exact card_erase_of_mem (min'_mem _ _)
  rename_i n
  rw [not_nonempty_iff_eq_empty.mp n];rfl

def Pick (M D : Labels s) : Prop :=
  M.card%2=1 ∧ (exception M.card D.card (s-M.card) ∨ D ⊆ omitOne M)
instance pickDec (M D : Labels s) : Decidable (Pick M D) := by unfold Pick;infer_instance

def chosen (s i : ℕ) := (bounded s i).filter fun p => Pick (ordinary p) (doubles p)
abbrev Chosen (s i : ℕ) := ↥(chosen s i)

lemma chosen_iff (p : Profile s i) :
    p∈chosen s i ↔ admissible p ∧ Pick (ordinary p) (doubles p) := by simp [chosen]

lemma hidden_cases {m d k : ℕ} (n : k+d≠0) :
    hidden m d k =
      if m%2=1 then (if exception m d k then m.choose d else (m-1).choose d) else 0 := by
  by_cases o : m%2=1
  · have g : ¬extraVisible m d k := by unfold extraVisible;omega
    rw [hidden,if_neg g,if_pos o,H,if_neg n,if_neg (by omega),if_neg (by omega)]
    by_cases t : exception m d k
    · rw [if_pos t,if_pos (show k=0 ∧ d=1 ∧ m%4=1 from t),t.2.1,Nat.choose_one_right]
    rw [if_neg t,if_neg (show ¬(k=0 ∧ d=1 ∧ m%4=1) from t)]
  rw [if_neg o]
  by_cases h : 4≤m
  · exact if_pos (show extraVisible m d k from ⟨n,h,by omega⟩)
  have e : m=0 ∨ m=2 := by omega
  rw [hidden,H,if_neg n,if_pos e];split <;> rfl

lemma chosen_by_size (M : Labels s) (d : ℕ) (n : s-M.card+d≠0) :
    (∑ D ∈ M.powersetCard d, if Pick M D then 1 else 0) = hidden M.card d (s-M.card) := by
  rw [hidden_cases n,←sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  by_cases e : M.card%2=1
  · rw [if_pos e]
    by_cases k : exception M.card d (s-M.card)
    · rw [if_pos k,filter_true_of_mem (fun D m =>
        ⟨e,Or.inl (by rw [(mem_powersetCard.mp m).2];exact k)⟩),card_powersetCard]
    have q : {D∈M.powersetCard d | Pick M D} = (omitOne M).powersetCard d := by
      ext D
      rw [mem_filter,mem_powersetCard,mem_powersetCard,Pick]
      constructor
      · rintro ⟨⟨_,r⟩,_,a|a⟩
        · rw [r] at a;contradiction
        exact ⟨a,r⟩
      rintro ⟨a,b⟩;exact ⟨⟨a.trans (omitOne_sub _),b⟩,e,Or.inr a⟩
    rw [if_neg k,q,card_powersetCard,omitOne_card]
  rw [if_neg e,filter_false_of_mem (fun _ _ h => e h.1),card_empty]

end
end Br4.Polar

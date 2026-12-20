import MarkUsage

/-! A short block forces a zero marked evaluation before taking any path reading. -/
namespace Br4.NextMark
open Burnside Finset Marks
noncomputable section
variable {i s : ℕ} {I : Type} {l w : List I} {v : LV.V I}
set_option maxHeartbeats 1100000

open Subgroup Lists
variable {r : ℕ} (p : Fin r → Fin s) (a : Fin s)

lemma fiber_len :
    (Polar.fiber p a).length=((List.finRange r).map p).count a := by
  unfold Polar.fiber
  induction List.finRange r with
  | nil => rfl
  | cons x l ih =>
    rw [List.filter_cons,List.map_cons,List.count_cons]
    by_cases k : p x=a <;> simp [k,ih]

lemma marked_eval (b : Fin s) :
    mark r (Polar.expand p (x b)) = ((Polar.fiber p b).map (Marks.b r)).prod := by
  rw [Polar.expand,lift_x,map_list_prod,List.map_map]
  rfl

lemma used_word (z : Inputs s i) :
    mark r (Polar.expand p (word s i z)) ∈
      used (Polar.fiber p a).toFinset ((inputsList s i z).count a) := by
  have g (j) (m : j∈Polar.fiber p a) : j∈(Polar.fiber p a).toFinset := List.mem_toFinset.mpr m
  induction i with
  | zero =>
    change Fin s at z
    rw [word,inputsList,marked_eval]
    by_cases k : z=a
    · subst z;rw [List.count_singleton_self];exact usage_first _ g
    simp only [List.count_cons,List.count_nil,beq_iff_eq,k,if_false]
    exact usage_zero _ _
  | succ i ih =>
    change Inputs s i × Fin s at z
    rw [word,br_map,br_map,inputsList,List.count_append,marked_eval]
    by_cases k : z.2=a
    · rw [k,List.count_singleton_self];exact usage_product (ih z.1) _ g
    simp only [List.count_cons,List.count_nil,beq_iff_eq,k,if_false,add_zero]
    exact bracket_left (ih z.1) _

lemma short_word (z : Inputs s i)
    (k : (Polar.fiber p a).length < (inputsList s i z).count a) :
    mark r (Polar.expand p (word s i z))=1 :=
  usage_high (used_word p a z) (lt_of_le_of_lt (List.toFinset_card_le _) k)

variable {p : Mark (i+1) → Fin s} {P : Chart (i+1)}
lemma Paired.short (h : Paired p P) (hi : 3≤ i) (z : Inputs s i)
    (k : (Polar.fiber p a).length < (inputsList s i z).count a) :
    h.test hi (entry s i z)=1 := by
  have q := h.on_element hi ⟨_,(spans_words s i).mem z⟩
  rw [component_zero (by omega) (short_word p a z k),map_one] at q
  exact q

end
end Br4.NextMark

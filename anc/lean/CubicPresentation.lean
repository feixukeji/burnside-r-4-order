import ListPresentation

/-! Universal presentation of the multilinear list relations using only
full-support contextual cubic sums. A test need only satisfy those rows. -/
namespace Br4.Marks
open Burnside Subgroup
variable {r : ℕ} {A : Type*} [CommGroup A]

def allowed (alphabet : Actors r) (F : Actors r → A) :=
  (∀ w, w.Perm alphabet → F w * F w = 1) ∧
  ∀ s w t : Actors r, (s++w++t).Perm alphabet →
    ((shuffles w).map (fun z => F (s++z++t))).prod = 1

def pad (alphabet : Actors r) (F : Actors r → A) (w : Actors r) :=
  if w.Perm alphabet then F w else 1

theorem complete_test {alphabet : Actors r} (nod : alphabet.Nodup)
    {F : Actors r → A} (ok : allowed alphabet F) : Legal (pad alphabet F) := by
  constructor
  · intro w
    unfold pad
    split
    · exact ok.1 _ (by assumption)
    · exact one_mul _
  constructor
  · intro w hw
    exact if_neg (fun h : w.Perm alphabet => hw (h.nodup_iff.mpr nod))
  · intro s w t _
    by_cases matchTotal : (s++w++t).Perm alphabet
    · refine Eq.trans (congrArg List.prod (List.map_congr_left ?_)) (ok.2 _ _ _ matchTotal)
      intro v hv
      apply if_pos
      exact (((shuffle_perm hv).append_left s).append_right t).trans matchTotal
    · apply List.prod_eq_one
      intro v hv
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
      apply if_neg
      intro h
      exact matchTotal ((((shuffle_perm hz).symm.append_left s).append_right t).trans h)

/-- Proposition 5 in universal-property form. Exactly the relations forced
by the binary list presentation hold in the full multilinear layer.
The root never occurs among the actors. -/
theorem presentation (hr : 2 ≤ r) (l : Fin r) (alphabet : Actors r)
    (nod : (l::alphabet).Nodup) (all : ∀ i : Fin r, i ∈ l::alphabet)
    (rows : List (Actors r)) (lists : ∀ w ∈ rows, w.Perm alphabet) :
    listProduct l rows ∈ L (B r) r ↔
    ∀ (D : Type) [CommGroup D] (f : Actors r → D),
      allowed alphabet f → (rows.map f).prod = 1 := by
  obtain ⟨avoid,nd⟩ := List.nodup_cons.mp nod
  have no (w) (hw : w ∈ rows) : l ∉ w :=
    fun h => avoid ((lists _ hw).mem_iff.mp h)
  have cover (w) (hw : w ∈ rows) (i : Fin r) : i=l ∨ i ∈ w :=
    (List.mem_cons.mp (all i)).imp_right (lists _ hw).mem_iff.mpr
  rw [list_test_iff hr _ _ no cover]
  constructor
  · intro h D inst f hf
    refine Eq.trans (congrArg List.prod (List.map_congr_left ?_))
      (h D (pad alphabet f) (complete_test nd hf))
    intro w hw
    exact (if_pos (lists w hw)).symm
  · intro h D inst f hf
    apply h D f
    refine ⟨fun w _ => hf.1 _,?_⟩
    intro s w t e
    have ht := e.nodup_iff.mpr nd
    exact hf.2.2 s w t (List.nodup_append.mp (List.nodup_append.mp ht).1).2.1

end Br4.Marks

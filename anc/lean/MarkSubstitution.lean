import CollectTwo

/-! The extra-mark test ignores projection onto the original full support. Inputs with other labels are fixed by deletion of either reserved mark. -/
namespace Br4.NextMark
open Burnside Forms Finset Subgroup
noncomputable section
variable {r i s : ℕ}
set_option maxHeartbeats 1100000

variable {p : Fin r → Fin s} {j : Fin r} {c : Fin s}

lemma block_erase (p : Fin r → Fin s) (j : Fin r) {c : Fin s} (ne : c ≠ p j) :
    Br4.erase r j.val (Polar.expand p (x c))=Polar.expand p (x c) := by
  rw [Polar.expand,lift_x,map_list_prod,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro a m
  have g : a≠j := fun h => ne (((Polar.fiber_iff p c a).mp m).symm.trans (congrArg p h))
  simp [Br4.erase,Fin.ext_iff.mpr.mt g]

lemma block_miss {z : Inputs s i} (p : Fin r → Fin s) (j : Fin r) (m : ¬(p j).val ∈ letters s i z) :
    Br4.erase r j.val (Polar.expand p (word s i z))=Polar.expand p (word s i z) := by
  induction i with
  | zero =>
    change Fin s at z
    rw [word]
    exact block_erase p j fun h => m (by simp [letters,h])
  | succ i ih =>
    change Inputs s i × Fin s at z
    rw [letters,mem_insert,not_or] at m
    rw [word,br_map,br_map,ih m.2,block_erase p j (fun h => m.1 (congrArg Fin.val h.symm))]

lemma Paired.keep {μ : Mark (i+1) → Fin s} {P : Chart (i+1)} (h : Paired μ P) (hi : 3≤ i)
    (m : Function.Surjective μ) (v : layer s i) :
    h.test hi (Br4.keep s i s v)=h.test hi v := by
  have b : (⊤ : Subgroup (layer s i)) ≤
      ((h.test hi).comp (Br4.keep s i s)).eqLocus (h.test hi) := by
    rw [←generates,closure_le]
    rintro _ ⟨z,rfl⟩
    change h.test hi (Br4.keep s i s (entry s i z))=h.test hi (entry s i z)
    rw [keep_entry]
    split
    · rfl
    rename_i g
    obtain ⟨k,mk,bk⟩ := Finset.not_subset.mp g
    obtain ⟨j,n⟩ := m ⟨k,mem_range.mp mk⟩
    have t := h.on_element hi ⟨_,(spans_words s i).mem z⟩
    rw [component_miss (block_miss μ j (z:=z) (by rw [n];exact bk)),map_one] at t
    rw [map_one];exact t.symm
  exact b (mem_top _)

def other (c : Fin s) (v : Slot (B s)) :=
  ∃ i : Fin s, i ≠ c ∧ (v=letter (x i) ∨ v=square (x i))

lemma other.fixed {v : Slot (B s)} (t : other c v) (m : p j=c) :
    avoids j (Fold.raised (Polar.expand p) v) := by
  obtain ⟨b,ne,rfl|rfl⟩ := t
  · exact block_erase _ j (by rw [m];exact ne)
  rw [Fold.raised_square]
  change Br4.erase _ _ ((Polar.expand p (x b))^2)=_
  rw [map_pow,block_erase _ j (by rw [m];exact ne)];rfl

lemma feed_map {A D : Type} [Group A] [Group D] (f : A →* D)
    (u : A) (t : List (Slot A)) (w : List (Slot D))
    (g : w.map Slot.val=t.map (f ∘ Slot.val)) : f (feed u t)=feed (f u) w := by
  rw [feed,Marks.act_map,feed]
  simp only [Marks.act,←List.foldl_map (f:=f ∘ Slot.val) (g:=bracket),
    ←List.foldl_map (f:=Slot.val) (g:=bracket),g]

lemma feed_raised (p : Fin r → Fin s) (u : B s) (t : List (Slot (B s))) :
    Polar.expand p (feed u t) = feed (Polar.expand p u) (t.map (Fold.raised (Polar.expand p))) :=
  feed_map _ _ _ _ (by rw [List.map_map];rfl)

end
end Br4.NextMark

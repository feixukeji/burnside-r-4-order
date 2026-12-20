import TracePeel

/-! Descent through the full-support Engel part can be checked on any representatives satisfying its edge and vertex specifications. -/
namespace Br4.NextMark
open Burnside Forms
noncomputable section
variable {i s : ℕ}
set_option maxHeartbeats 1100000

open Subgroup Lists
variable {μ : Mark (i+1) → Fin s} {P : Chart (i+1)}

lemma pass_names (hs : 5≤s) (hi : 3≤ i) (t : Paired μ P) (o : Fin s)
    (supply : ∀ j : ↥(Engel.indices o i), ∃ v∈L (B s) i,
      Engel.spec o j.val i (q (i+1) v) ∧ capture hi μ P v=0) :
    Polar.Pass hi t := by
  have sub : Engel.names o i ≤ (t.test hi).ker.map (layer s i).subtype := by
    rw [Engel.names,closure_le]
    rintro _ ⟨j,rfl⟩
    obtain ⟨v,m,h,k⟩ := supply j
    refine ⟨projectLayer s i ⟨v,m⟩,?_,?_⟩
    · apply MonoidHom.mem_ker.mpr
      rw [t.on_element]
      exact Multiplicative.toAdd.injective k
    change q (i+1) v=Engel.name o i j
    unfold Engel.name
    rw [dif_pos (show ∃ w, Engel.spec o j.val i w from ⟨_,h⟩)]
    exact Engel.unique_spec hs h (Classical.choose_spec _)
  intro z m
  obtain ⟨r,g,e⟩ := sub (Engel.portion_le o hs (show Polar.view s i z∈Engel.portion s i from m))
  have u : r=z.val := Subtype.ext e
  subst r;exact g

lemma exposure {A : Type} [DecidableEq A] {l : List A} (w : List A) (nd : w.Nodup)
    (m : ∀ a∈w, a∈l) (d : l.Nodup) : ∃ t, (w++t).Perm l := by
  induction w generalizing l with
  | nil => exact ⟨_,.refl _⟩
  | cons a w ih =>
    have b := m a List.mem_cons_self
    obtain ⟨k,n⟩ := List.nodup_cons.mp nd
    obtain ⟨t,q⟩ := ih n (l:=l.erase a) (fun i h => (List.mem_erase_of_ne
      (fun e : i=a => k (e ▸ h))).mpr (m _ (List.mem_cons_of_mem _ h))) (d.erase _)
    exact ⟨t,(q.cons a).trans (List.perm_cons_erase b).symm⟩

lemma choose_free {s : ℕ} (l : List (Fin s)) (h : l.length<s) :
    ∃ a : Fin s, a∉l := by
  by_contra! m
  have k := List.Subperm.length_le ((List.nodup_finRange _).subperm (l₂:=l) (fun j _ => m j))
  rw [List.length_finRange] at k
  omega

end
end Br4.NextMark

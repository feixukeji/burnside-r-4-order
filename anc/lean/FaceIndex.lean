import FaceLayout

/-! Separate copies of letters which occur both among the doubled and
among the single positions. -/
namespace Br4.Face
open Finset
noncomputable section
variable {s r : ℕ}
set_option maxHeartbeats 1000000

structure Match (f : Fin r → Fin s) (X : SetOf r) (Y : SetOf s) : Prop where
  into : ∀ j ∈ X, f j ∈ Y
  inj : ∀ a ∈ X, ∀ b ∈ X, f a = f b → a = b
  onto : ∀ b ∈ Y, ∃ a ∈ X, f a = b

variable {f : Fin r → Fin s} {X : SetOf r} {Y : SetOf s}

lemma Match.of_equiv (u : X ≃ Y) (h : ∀ j (m : j ∈ X), f j = (u ⟨j,m⟩).val) :
    Match f X Y := by
  refine ⟨fun j m => by rw [h j m];exact Subtype.property _,?_,?_⟩
  · intro a ma b mb e
    rw [h a ma,h b mb] at e
    exact congrArg Subtype.val (u.injective (Subtype.ext e))
  intro b mb
  let j := u.symm ⟨b,mb⟩
  exact ⟨j.val,j.property,(h _ j.property).trans (congrArg Subtype.val (u.apply_symm_apply _))⟩

lemma Match.perm (h : Match f X Y) : (X.toList.map f).Perm Y.toList := by
  apply (List.perm_ext_iff_of_nodup
    (List.Nodup.map_on (fun a ha b hb => h.inj a (mem_toList.mp ha) b (mem_toList.mp hb))
      (nodup_toList X)) (nodup_toList Y)).mpr
  intro a
  simp only [List.mem_map,mem_toList]
  exact ⟨by rintro ⟨b,m,rfl⟩;exact h.into b m,h.onto a⟩

lemma Match.erase (h : Match f X Y) {j : Fin r} (m : j ∈ X) :
    Match f (X.erase j) (Y.erase (f j)) := by
  refine ⟨?_,fun a p b q => h.inj a (mem_erase.mp p).2 b (mem_erase.mp q).2,?_⟩
  · intro a p
    obtain ⟨ne,u⟩ := mem_erase.mp p
    exact mem_erase.mpr ⟨fun eq => ne (h.inj _ u _ m eq),h.into _ u⟩
  intro b q
  obtain ⟨ne,u⟩ := mem_erase.mp q
  obtain ⟨a,p,rfl⟩ := h.onto _ u
  exact ⟨a,mem_erase.mpr ⟨fun eq => ne (congrArg f eq),p⟩,rfl⟩

theorem split_labels (D R : SetOf s) (len : D.card+R.card=r) (U : SetOf r) (le : U.card ≤ D.card) :
    ∃ (H : SetOf r) (g : Fin r → Fin s), U ⊆ H ∧ Match g H D ∧ Match g (rest H) R := by
  obtain ⟨H,u,_,h⟩ := exists_subsuperset_card_eq (subset_univ U) le
    (show D.card ≤ (univ : SetOf r).card by rw [card_univ,Fintype.card_fin];omega)
  let d := equivOfCardEq h
  let t := equivOfCardEq (show (rest H).card=R.card by rw [rest_card];omega)
  have m (j : Fin r) (v : j ∉ H) : j ∈ rest H := mem_sdiff.mpr ⟨mem_univ _,v⟩
  let g (j : Fin r) : Fin s := if v : j ∈ H then d ⟨j,v⟩ else t ⟨j,m j v⟩
  exact ⟨H,g,u,Match.of_equiv d (fun j v => dif_pos v),
    Match.of_equiv t (fun j v => dif_neg (mem_sdiff.mp v).2)⟩

end
end Br4.Face

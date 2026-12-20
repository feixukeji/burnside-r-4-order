import TagFacts

/-! Witness layouts with one ordinary actor outside the selected singleton. Tags are distinct before identification, even at repeated letters. -/
namespace Br4.NextMark
open Burnside Forms Finset
noncomputable section
variable {i s : ℕ} {μ : Mark (i+1) → Fin s} {c : Fin s} {P : Chart (i+1)}
variable {K D R : List (Fin s)}
set_option maxHeartbeats 1100000

open LV
variable {t : List (Tag s)}

lemma Supply.layout (h : Supply μ c K D R) (q : t.Perm ((D++R).map fstTag)) :
    Layout μ c (tagRole K D) (pairs (wideTags K)) t := by
  rw [tag_pairs]
  refine ⟨?_,?_,h.outside.rest q⟩
  · rw [names,List.map_map,show (fun d : Tag s × Tag s => (tagRole K D d.1).label) ∘
        (fun j => (fstTag j,sndTag j)) = id from rfl,List.map_id]
    exact ((tag_labels K D q).append_left _).trans h.all
  intro a b k
  obtain ⟨j,m,e⟩ := List.mem_map.mp k
  cases e
  rw [role_first (List.mem_append_left _ m),role_second]
  exact ⟨fun e => h.outside.untouched h.single (List.mem_append_left _ (e ▸ m)),rfl,h.threes _ m⟩

lemma Supply.initial {x : Fin s} (h : Supply μ c [] (x::D) R)
    (q : t.Perm ((D++R).map fstTag)) :
    Layout μ c (tagRole [] D) [(fstTag x,sndTag x)] t := by
  have d : (x::(D++R)).Nodup := h.nd
  have n := (List.nodup_cons.mp d).1
  refine ⟨((tag_labels [] D q).cons x).trans h.all,?_,h.except.rest q⟩
  intro a b m
  have k := List.mem_singleton.mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
  have r : tagRole [] D (fstTag x)=⟨x,false⟩ := by
    have j : x∉D := fun k => n (List.mem_append_left _ k)
    simp [tagRole,fstTag,j]
  rw [r,role_second]
  exact ⟨fun e => n (List.mem_append_right _ ((show x=c from e).symm ▸ h.single)),rfl,h.twos _ List.mem_cons_self⟩

lemma Supply.order {a : Tag s} (h : Supply μ c K D R) (q : (a::t).Perm ((D++R).map fstTag)) :
    (a::wide (wideTags K) t).Nodup := by
  have d := tag_nodup h.nd
  have r : (a::wide (wideTags K) t).Perm (wide (wideTags K) ((D++R).map fstTag)) := by
    unfold wide
    exact List.perm_middle.symm.trans (q.append_left _)
  exact r.nodup_iff.mpr d

lemma initial_pair {x : Fin s} {a : Tag s} (h : Supply μ c [] (x::D) R)
    (q : (a::t).Perm ((D++R).map fstTag)) : (a::fstTag x::sndTag x::t).Nodup := by
  have nd : (x::(D++R)).Nodup := h.nd
  have o : (fstTag x::a::t).Nodup :=
    (q.cons _).nodup_iff.mpr (nd.map fst_inj)
  have n : sndTag x ∉ fstTag x::a::t := by
    intro k
    obtain ⟨j,_,e⟩ := List.mem_map.mp
      (show sndTag x ∈ (x::(D++R)).map fstTag from (q.cons _).mem_iff.mp k)
    simp [fstTag,sndTag] at e
  have p : (a::fstTag x::sndTag x::t).Perm (sndTag x::fstTag x::a::t) :=
    (List.perm_middle (l₁:=[a,fstTag x])).trans ((List.Perm.swap _ _ _).cons _)
  exact p.nodup_iff.mpr (List.nodup_cons.mpr ⟨n,o⟩)

end
end Br4.NextMark

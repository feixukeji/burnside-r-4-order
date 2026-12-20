import WitnessTags

/-! Labels and degree checks for all positions outside the distinguished triples or double. -/
namespace Br4.NextMark
open Burnside Forms Finset
noncomputable section
variable {i s : ℕ} {μ : Mark (i+1) → Fin s} {c : Fin s} {P : Chart (i+1)}
variable {K D R : List (Fin s)}
set_option maxHeartbeats 1100000

open LV

structure Outside (μ : Mark (i+1) → Fin s) (c : Fin s) (K D R : List (Fin s)) : Prop where
  nd : (K++(D++R)).Nodup
  c_in : c ∈ R
  twos : ∀ a∈D, (Polar.fiber μ a).length=2
  ones : ∀ a∈R, (Polar.fiber μ a).length=if a=c then 2 else 1

lemma Supply.outside (h : Supply μ c K D R) : Outside μ c K D R :=
  ⟨h.nd,h.single,h.twos,h.ones⟩
lemma Supply.except {x : Fin s} (h : Supply μ c [] (x::D) R) : Outside μ c [] D R :=
  ⟨h.nd.tail,h.single,fun _ m => h.twos _ (List.mem_cons_of_mem _ m),h.ones⟩

lemma Outside.untouched (h : Outside μ c K D R) {j : Fin s} (m : j∈R) : j∉K++D := by
  have nd := h.nd
  rw [←List.append_assoc] at nd
  exact fun z => (List.nodup_append.mp nd).2.2 _ z _ m rfl

lemma Outside.rest (h : Outside μ c K D R) {t : List (Tag s)} (q : t.Perm ((D++R).map fstTag))
    (a : Tag s) (m : a∈t) :
    if (tagRole K D a).label=c then (tagRole K D a).sq=false ∧ (Polar.fiber μ c).length=2
    else (Polar.fiber μ (tagRole K D a).label).length=(tagRole K D a).charge := by
  obtain ⟨j,m₁,rfl⟩ := List.mem_map.mp (q.mem_iff.mp m)
  rcases List.mem_append.mp m₁ with u|u
  · have ne : j≠c := fun e => h.untouched h.c_in (List.mem_append_right _ (e ▸ u))
    rw [role_first (List.mem_append_right K u),if_neg ne]
    exact h.twos _ u
  have k : tagRole K D (fstTag j)=⟨j,false⟩ := by
    rw [tagRole,show (fstTag j).1=j from rfl,decide_eq_false (fun m => h.untouched u m.2)]
  rw [k]
  split
  · rename_i z
    exact ⟨rfl,by simpa using h.ones _ h.c_in⟩
  rename_i z
  exact (h.ones _ u).trans (if_neg z)

lemma Outside.map (h : Outside μ c K D R) :
    ((D++R).map fstTag).map (input (tagRole K D)) =
      (D.map x).map square ++ (R.map x).map letter := by
  rw [List.map_append,List.map_append,List.map_map,List.map_map,List.map_map,List.map_map]
  exact congrArg₂ (·++·)
    (List.map_congr_left (fun _ u => role_slot (List.mem_append_right _ u)))
    (List.map_congr_left (fun _ u => role_plain (h.untouched u)))

lemma tag_labels (K D : List (Fin s)) {t : List (Tag s)} (q : t.Perm ((D++R).map fstTag)) :
    (labels (tagRole K D) t).Perm (D++R) := by
  have k := q.map fun i => (tagRole K D i).label
  rw [List.map_map,show ((fun i => (tagRole K D i).label) ∘ fstTag)=id from rfl,List.map_id] at k
  exact k

lemma tag_pairs (K : List (Fin s)) :
    pairs (wideTags K) = K.map fun i => (fstTag i,sndTag i) := by
  rw [wideTags,pairs,List.map_map];rfl

lemma supply_sq {a b : Tag s} (h : (a,b)∈pairs (wideTags K)) (D : List (Fin s)) :
    (tagRole K D a).sq=true := by
  rw [tag_pairs] at h
  obtain ⟨i,m,e⟩ := List.mem_map.mp h
  cases e;rw [role_first (List.mem_append_left _ m)]

end
end Br4.NextMark

import DoubleSignal

/-! Matching the synthetic indices with the original squared and unsquared slots of the profile. -/
namespace Br4.NextMark
open Burnside Forms Finset
noncomputable section
variable {i s : ℕ} {μ : Mark (i+1) → Fin s} {c : Fin s} {P : Chart (i+1)}
variable {K D R : List (Fin s)}
set_option maxHeartbeats 1100000

open LV

def initialSlots (K D : List (Fin s)) (q : Tag s) :=
  if q.1 ∈ K then letter (x q.1) else input (tagRole K D) q

lemma labels_same (K D : List (Fin s)) :
    Fold.Same (initialSlots K D) (wideTags K) := by
  intro a b c h
  obtain ⟨i,m,e⟩ := List.mem_map.mp h
  cases e
  exact ⟨x i,by simp [initialSlots,fstTag,m],by simp [initialSlots,midTag,m],
    by simp [initialSlots,sndTag,m]⟩

lemma labels_names (K D : List (Fin s)) :
    Fold.names (initialSlots K D) (wideTags K)=K.map x := by
  rw [Fold.names,wideTags,List.map_map]
  apply List.map_congr_left
  intro i m
  simp [initialSlots,fstTag,m,letter]

variable {t : List (Tag s)} {a : Tag s}

lemma outside_labels (h : Supply μ c K D R) (q : t.Perm ((D++R).map fstTag)) :
    t.map (initialSlots K D)=t.map (input (tagRole K D)) := by
  apply List.map_congr_left
  intro j mj
  rw [initialSlots,if_neg]
  obtain ⟨b,r,rfl⟩ := List.mem_map.mp (q.mem_iff.mp mj)
  exact fun m => (List.nodup_append.mp h.nd).2.2 b m b r rfl

lemma tags_twins (K D : List (Fin s)) (t : List (Tag s)) :
    (narrow (wideTags K) t).map (input (tagRole K D))=
      Fold.twins (K.map x)++t.map (input (tagRole K D)) := by
  have aux (L : List (Fin s)) (h : L⊆K) :
      (narrow (wideTags L) t).map (input (tagRole K D))=
      Fold.twins (L.map x)++t.map (input (tagRole K D)) := by
    induction L with
    | nil => rfl
    | cons i l ih =>
      rw [show wideTags (i::l)=(fstTag i,midTag i,sndTag i)::wideTags l from rfl,
        narrow_cons,List.map_cons,List.map_cons,List.map_cons,ih (fun _ m => h (List.mem_cons_of_mem _ m)),
        role_slot (List.mem_append_left D (h List.mem_cons_self)),Fold.twins,
        List.cons_append,List.cons_append,input,role_second]
      rfl
  exact aux _ (List.Subset.refl _)

lemma labels_read {C : Type} [AddCommGroup C] [Module LV.F C] (G : Fold.Reading (B s) C)
    (u : Slot (B s)) (h : Supply μ c K D R) (q : (a::t).Perm ((D++R).map fstTag))
    (v : V (Tag s)) (m : v∈words (narrow (wideTags K) t)) :
    Fold.read (law s) G u (initialSlots K D) (unfoldAll (wideTags K) v)=
    Fold.read (law s) G u (input (tagRole K D)) v := by
  obtain ⟨g,p,r⟩ := Fold.read_all (law s) G u (h.order q).tail (labels_same K D)
  have k := outside_labels h q
  rw [List.map_cons,List.map_cons,List.cons.injEq] at k
  rw [labels_names,k.2,←tags_twins] at p
  rw [r v m]
  exact Fold.read_eq _ _ m (List.map_inj_left.mp p)

end
end Br4.NextMark

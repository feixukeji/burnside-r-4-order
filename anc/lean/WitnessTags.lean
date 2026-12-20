import MarkSupply

/-! Distinct indices for witnesses. Each old label has a main tag, an ordinary copy and a reserved third index when needed. -/
namespace Br4.NextMark
open Burnside Forms Finset
noncomputable section
variable {i s : ℕ} {μ : Mark (i+1) → Fin s} {c : Fin s} {P : Chart (i+1)}
variable {K D R : List (Fin s)}
set_option maxHeartbeats 1100000

abbrev Tag (s : ℕ) := Fin s × Fin 3
def fstTag (j : Fin s) : Tag s := (j,0)
def sndTag (j : Fin s) : Tag s := (j,1)
def midTag (j : Fin s) : Tag s := (j,2)
def wideTags (K : List (Fin s)) : LV.Blocks (Tag s) :=
  K.map fun j => (fstTag j,midTag j,sndTag j)

def tagRole (K D : List (Fin s)) (j : Tag s) : Position s :=
  ⟨j.1,decide (j.2=0 ∧ j.1∈K++D)⟩

lemma role_first {j : Fin s} (h : j∈K++D) :
    tagRole K D (fstTag j)=⟨j,true⟩ := by simp [tagRole,fstTag,h]
lemma role_second (K D : List (Fin s)) (j : Fin s) :
    tagRole K D (sndTag j)=⟨j,false⟩ := by simp [tagRole,sndTag]
lemma role_slot {j : Fin s} (h : j∈K++D) :
    input (tagRole K D) (fstTag j)=square (x j) := by rw [input,role_first h];rfl
lemma role_plain {j : Fin s} (h : j∉K++D) :
    input (tagRole K D) (fstTag j)=letter (x j) := by
  simp [input,Position.slot,tagRole,fstTag,show ¬(j∈K ∨ j∈D) by simpa using h]

lemma fst_inj : Function.Injective (fstTag (s:=s)) := fun _ _ h => congrArg Prod.fst h

lemma tag_nodup (h : (K++R).Nodup) :
    (LV.wide (wideTags K) (R.map fstTag)).Nodup := by
  induction K with
  | nil => exact (List.nodup_append.mp h).2.1.map fst_inj
  | cons j K ih =>
    rw [List.cons_append,List.nodup_cons] at h
    have g : ∀ a∈LV.wide (wideTags K) (R.map fstTag), (a : Tag s).1∈K++R := by
      intro a m
      rw [LV.wide,wideTags,List.flatMap_map,List.mem_append] at m
      rcases m with m|m
      · obtain ⟨i,b,k⟩ := List.mem_flatMap.mp m
        simp only [List.mem_cons,List.not_mem_nil,or_false] at k
        rcases k with rfl|rfl|rfl <;> exact List.mem_append_left _ b
      obtain ⟨i,b,rfl⟩ := List.mem_map.mp m
      exact List.mem_append_right _ b
    have off (i : Fin 3) : (j,i)∉LV.wide (wideTags K) (R.map fstTag) := fun k => h.1 (g _ k)
    rw [show wideTags (j::K)=(fstTag j,midTag j,sndTag j)::wideTags K from rfl,LV.wide_cons]
    simp [fstTag,midTag,sndTag,off,ih h.2]

lemma tag_root {l : List (Fin s)} (nd : l.Nodup) (n : 2≤l.length) (m : c∈l) :
    ∃ (a : Tag s) (r : List (Tag s)), (a::r).Perm (l.map fstTag) ∧ a.1≠c ∧ fstTag c∈r := by
  have q := (List.perm_cons_erase m).symm
  have b := q.length_eq
  generalize g : l.erase c=t at q b
  cases t with
  | nil => simp at b;omega
  | cons a t =>
    have p := (List.Perm.swap _ _ _).trans q
    exact ⟨fstTag a,fstTag c::t.map fstTag,p.map fstTag,
      fun e => (List.nodup_cons.mp (p.nodup_iff.mpr nd)).1 (List.mem_cons.mpr (Or.inl e)),
      List.mem_cons_self⟩

end
end Br4.NextMark

import TripleSignal

/-! The top-weight word has nonzero value in its actual profile. At m=1 killing the candidate would force the whole profile to be zero. -/
namespace Br4.NextMark
open Burnside Forms Finset
noncomputable section
variable {i s : ℕ} {μ : Mark (i+1) → Fin s} {c : Fin s} {P : Chart (i+1)}
variable {K D R : List (Fin s)}
set_option maxHeartbeats 1100000

open LV
variable {d : Circuit μ c P} {hi : 3≤ i}

lemma turns_to_raw {A C : Type} [Group A] [AddCommGroup C] [Module F C]
    (e : ExpFour A) (G : Fold.Reading A C) (K : List A) (L : List (Slot A)) :
    Fold.family e G (Fold.twins K++L) ≤ Fold.family e G (Fold.triple K++L) := by
  induction K generalizing L with
  | nil => exact le_rfl
  | cons a K ih =>
    rw [Fold.twins,List.cons_append,List.cons_append,Fold.triple_cons,List.cons_append,
      List.cons_append,List.cons_append,Fold.family_perm e G (List.Perm.swap _ _ _)]
    refine (Fold.expand_square e G (letter a) a _).trans ?_
    let b := [letter a,letter a,letter a]
    have p (B : List (Slot A)) : (letter a::letter a::letter a::(B++L)).Perm (B++(b++L)) := by
      have t : (b++B).Perm (B++b) := List.perm_append_comm
      simpa only [List.append_assoc,b,List.cons_append,List.nil_append] using t.append_right L
    rw [Fold.family_perm e G (p _),Fold.family_perm e G (p _)]
    exact ih _

theorem top_signal (h : Supply μ c K [] [c]) (hs : 5≤s)
    (pass : Polar.Pass hi d.toPaired) :
    Fold.key (law s) (sampled pass) (K.map x) [] [x c]=1 := by
  let S := fstTag c
  let p := pairs (wideTags K)
  let f := tagRole K []
  have q : [S].Perm (([]++[c]).map fstTag) := .refl _
  have n := h.size
  simp only [List.length_nil,List.length_cons] at n
  have nd : (pack p [S]).Nodup := (tag_nodup h.nd).sublist (wide_sub _ _)
  have big : 2≤p.length := by simp [p,pairs,wideTags];omega
  obtain ⟨a,b,t,k,g,j,u⟩ := top_detect (fun a => (f a).sq)
    (p:=p) (fun _ _ m => supply_sq m _) nd big
  have off : (f a).label≠c := by
    intro e
    have hit := k.mem_iff.mp List.mem_cons_self
    have d₁ : a.1∈K := by
      rw [pack_right] at hit
      have t := (List.mem_append.mp hit).resolve_right (by simpa using g)
      have t' := (wide_sub (wideTags K) []).subset t
      rw [wide,wideTags,List.append_nil,List.flatMap_map] at t'
      obtain ⟨j,hj,r⟩ := List.mem_flatMap.mp t'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at r
      rcases r with rfl|rfl|rfl <;> exact hj
    change a.1=c at e
    exact h.outside.untouched h.single (List.mem_append_left _ (e ▸ d₁))
  have z := (h.layout q).score (d:=d) (z:=S) List.mem_cons_self rfl
    (k.nodup_iff.mpr nd) k off pass h.onto
  let G := sampled pass
  have mem : (1:F)∈Fold.family (law s) G (Fold.rawSlots (K.map x) [] [x c]) := by
    have l : Fold.triple (K.map x)++[letter (x c)]=Fold.rawSlots (K.map x) [] [x c] := rfl
    rw [←l,←u,←z,List.map_cons,score_cons]
    apply turns_to_raw
    apply Fold.family_mem
    have a₁ := k.map (input f)
    have f₁ : input f S=letter (x c) := role_plain (h.outside.untouched h.single)
    rw [List.map_cons] at a₁
    change List.Perm _ ((narrow (wideTags K) [S]).map (input (tagRole K []))) at a₁
    rw [tags_twins,List.map_singleton,f₁] at a₁
    exact a₁
  rcases LV.cases₂ (Fold.key (law s) G (K.map x) [] [x c]) with zero|one
  · have r := Fold.key_bound (law s) G (K.map x) [] [x c] (by simp;omega) rfl
      (by intro e;have n₁ := congrArg List.length e;simp only [List.length_append,List.length_map,List.length_nil] at n₁;omega) zero
    have m := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero
      (show _ ≤ 0 from r))
    rw [m,Submodule.mem_bot] at mem;contradiction
  exact one

end
end Br4.NextMark

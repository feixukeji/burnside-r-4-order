import ProbeSemantics

namespace Br4.Probes
open Burnside Burnside.Model Burnside.Binary Subgroup
attribute [local irreducible] data Binary.bit
variable {r n : ℕ}

/-- Concatenate the binary readings of the different probes. Even a
collision in this encoding could only decrease the certified rank. -/
noncomputable def stack (a : ModelData) [Correct a] [Stable a] (n : ℕ) :
    List (Test r) → (layer r n →* XorRow)
  | [] => 1
  | f::t =>
    let l := Lists.read n (realize a f)
    let u := stack a n t
    { toFun := fun v => ⟨(l v).val ^^^ ((u v).val <<< spanWidth n)⟩
      map_one' := by apply XorRow.ext; simp
      map_mul' := by
        intro v w
        apply XorRow.ext
        simp only [map_mul,XorRow.mul,Nat.shiftLeft_xor_distrib]
        rw [Nat.xor_assoc,Nat.xor_assoc,←Nat.xor_assoc (l w).val, Nat.xor_comm (l w).val,Nat.xor_assoc _ (l w).val] }

lemma eval_mem {w : Candidate r} (len : w.length=n+1) :
    Lists.evalList w ∈ L (B r) n := by
  cases w with
  | nil => simp at len
  | cons j t =>
    simp only [List.length_cons,Nat.succ.injEq] at len
    subst n
    have m (l : Candidate r) (k : ℕ) (u : B r) (hu : u ∈ L (B r) k) :
        (l.map x).foldl bracket u ∈ L (B r) (k+l.length) := by
      induction l generalizing u k with
      | nil => exact hu
      | cons a l ih =>
        rw [List.length_cons,show k+(l.length+1)=k+1+l.length by omega]
        exact ih _ _ (next_mem hu _)
    simpa [Lists.evalList] using m t 0 _ (all_zero (x j))

lemma eval_full {w : Candidate r} (all : ∀ i : Fin r, i ∈ w) :
    Lists.evalList w ∈ joint r := by
  intro k hk
  let f := erase r k
  let i : Fin r := ⟨k,hk⟩
  have zero : f (x i) = 1 := by simp [f,erase,i]
  have kill (t : Candidate r) (u : B r) (h : f u = 1) :
      f ((t.map x).foldl bracket u) = 1 := by
    induction t generalizing u with
    | nil => exact h
    | cons a t ih =>
      rw [List.map_cons,List.foldl_cons]
      apply ih
      rw [br_map,h]
      simp [bracket]
  cases w with
  | nil => exact (List.not_mem_nil (all i)).elim
  | cons j t =>
    rw [Lists.evalList]
    rcases List.mem_cons.mp (all i) with e|h
    · subst j;exact kill t _ zero
    · obtain ⟨s,v,rfl⟩ := List.mem_iff_append.mp h
      rw [List.map_append,List.foldl_append,List.map_cons,List.foldl_cons]
      apply kill
      rw [br_map,zero]
      simp [bracket]

noncomputable def stacked (a : ModelData) [Correct a] [Stable a] (n : ℕ)
    (ts : List (Test r)) := (stack a n ts).restrict (killed r n r)

lemma stack_eq (a : ModelData) [Correct a] [Stable a] (ts : List (Test r)) {w : Candidate r}
    (len : w.length = n+1) :
    stack a n ts (Lists.projectLayer r n ⟨Lists.evalList w,eval_mem len⟩) =
      XorRow.mk (vector a n w ts) := by
  induction ts with
  | nil => rfl
  | cons f t ih =>
    rw [stack]
    apply XorRow.ext
    simp only [MonoidHom.coe_mk,OneHom.coe_mk,ih,Lists.read_project,vector]
    rw [single_ok a f _ len]
    rfl

lemma hit (a : ModelData) [Correct a] [Stable a] (n : ℕ) (ts : List (Test r))
    (w : Candidate r) (ok : legal w n = true) :
    XorRow.mk (vector a n w ts) ∈ (stacked a n ts).range := by
  simp only [legal,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at ok
  let v := Lists.projectLayer r n ⟨Lists.evalList w,eval_mem ok.1⟩
  have h : v ∈ killed r n r := by
    intro k hk
    apply Subtype.ext
    change q (n+1) (erase _ k (Lists.evalList w)) = 1
    rw [eval_full ok.2 k hk,map_one]
  exact ⟨⟨v,h⟩,stack_eq a ts ok.1⟩

lemma inside (a : ModelData) (n : ℕ) (ts : List (Test r))
    (ws : List (Candidate r)) (S : Subgroup XorRow)
    (has : ∀ w ∈ ws, legal w n = true → XorRow.mk (vector a n w ts) ∈ S) :
    Inside S (table a n ts ws).piv := by
  suffices aux : ∀ s, Inside S s.piv →
      Inside S (ws.foldl (fun z w => if legal w n then addRow z (vector a n w ts) else z) s).piv from
    aux _ (inside_empty _ _)
  induction ws with
  | nil => exact fun _ hs => hs
  | cons w t ih =>
    intro s hs
    apply ih (fun u hu => has _ (List.mem_cons_of_mem _ hu))
    dsimp only
    split
    · exact inside_add hs (has w List.mem_cons_self (by assumption))
    · exact hs

lemma rank_in (a : ModelData) (n : ℕ) (ts : List (Test r))
    (ws : List (Candidate r)) (S : Subgroup XorRow) [Finite S]
    (has : ∀ w ∈ ws, legal w n = true → XorRow.mk (vector a n w ts) ∈ S) :
    2^attained a n ts ws ≤ Nat.card S := by
  obtain ⟨t,card,mem⟩ := Model.double (inside a n ts ws S has) (ts.length * spanWidth n)
  let g : ↥t → S := fun i => ⟨⟨i.val⟩,(mem _ i.property).2⟩
  have inj : Function.Injective g := fun _ _ e =>
    Subtype.ext (congrArg (fun y : S => y.val.val) e)
  have b := Nat.card_le_card_of_injective g inj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,card] at b
  exact b

lemma image_lower (a : ModelData) [Correct a] [Stable a] (n : ℕ) (ts : List (Test r))
    (ws : List (Candidate r)) : 2^attained a n ts ws ≤ Nat.card (stacked a n ts).range := by
  let f := stacked a n ts
  letI : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  exact rank_in a n ts ws f.range (fun w _ => hit a n ts w)

theorem lower (a : ModelData) [Correct a] [Stable a] (n : ℕ) (ts : List (Test r))
    (ws : List (Candidate r)) : 2^attained a n ts ws ≤ full r n :=
  (image_lower a n ts ws).trans (Nat.card_le_card_of_surjective _
    (stacked a n ts).rangeRestrict_surjective)

end Br4.Probes

import WitnessRead

namespace Br4.Witness
open Burnside Scalar
variable {r s : ℕ}
set_option maxHeartbeats 700000

lemma top {w : Letters r} (l : w.length=r+1) : extension w = bit (Scalar.full w) := by
  unfold extension bit
  rw [l,if_neg (by omega : r+1 ≠ r),if_pos rfl]

lemma Setup.eval_perm (p : Setup s r) (i j : Fin s) {v w : Letters s}
    (h : v.Perm w) (hv : v.length=r) : p.eval i j v = p.eval i j w := by
  have eq (a : Fin r) :
      extension (a::v.map p.label) = extension (a::w.map p.label) := by
    rw [top (by simp [hv]),top (by simp [←h.length_eq,hv])]
    simp only [Scalar.full,((h.map p.label).cons a).mem_iff]
  rw [Setup.eval,Setup.eval,h.all_eq,Setup.translate,Setup.translate,
    Setup.translate,Setup.translate,eq,eq]

lemma Setup.last_pair (p : Setup s r) (a b c : Fin s) (t : Letters s)
    (ht : 2+t.length=r) :
    p.observe (Engel.value (r+1) a b c t) = p.eval b c (a::a::t) := by
  rw [p.eval_item _ _ _ _ ht,p.eval_perm b a (List.Perm.swap c a t) (by simp;omega),
    CharTwo.add_self_eq_zero,zero_add]

def allLive (k : Fin r) : Setup r r := ⟨id,fun _ => true,k⟩

/-- One independent coordinate for each possible triple letter. -/
lemma vertex_read (k i j : Fin r) (t : Letters r)
    (p : (i::j::t).Perm (List.finRange r)) :
    (allLive k).observe (Engel.value (r+1) i i j t) = if i=k then 1 else 0 := by
  have nd := p.nodup_iff.mpr (List.nodup_finRange _)
  have h := Engel.len p
  simp only [List.length_cons] at h
  have outside : j ∉ i::i::t := by simp at nd ⊢;exact ⟨Ne.symm nd.1.1,nd.2.1⟩
  have inside : ∀ a : Fin r, a ∈ j::i::i::t := by
    intro a
    have m := p.mem_iff.mpr (List.mem_finRange a)
    simp only [List.mem_cons] at m ⊢
    tauto
  have z : extension (i::i::i::t) = 0 := by
    rw [top (by simp;omega),Scalar.full,decide_eq_false (by
      intro m;exact outside (by simpa using m j))]
    rfl
  have u : extension (j::i::i::t) = 1 := by
    rw [top (by simp;omega),Scalar.full,decide_eq_true inside];rfl
  rw [Setup.last_pair _ _ _ _ _ (by omega)]
  simp [Setup.eval,Setup.translate,allLive,z,u]

variable [NeZero r]
def remove (k j : Fin (r+1)) : Fin r :=
  ⟨(Equiv.swap k 0 j).val-1,by
    have pos := Nat.pos_of_ne_zero (NeZero.ne r)
    omega⟩

def pure (k : Fin (r+1)) : Setup (r+1) r :=
  ⟨remove k,fun i => i != k,k⟩

lemma unskipped (k : Fin (r+1)) (j : Fin r) :
    ∃ i, i ≠ k ∧ remove k i = j := by
  refine ⟨Equiv.swap k 0 j.succ,?_,?_⟩
  · intro e
    have g := congrArg (Equiv.swap k 0) e
    simp at g
  · apply Fin.ext
    simp [remove]

lemma edge_read (k a b c : Fin (r+1)) (t : Letters (r+1)) (hb : b ≠ k)
    (p : (b::c::a::t).Perm (List.finRange (r+1))) :
    (pure k).observe (Engel.value (r+1) a b c t) = if c=k then 1 else 0 := by
  have h := Engel.len p
  simp only [List.length_cons] at h
  rw [Setup.last_pair _ _ _ _ _ (by omega)]
  by_cases ck : c=k
  · subst c
    have active : (a::a::t).all (pure k).live = true := by
      have off := (List.nodup_cons.mp (List.nodup_cons.mp
        (p.nodup_iff.mpr (List.nodup_finRange _))).2).1
      apply List.all_eq_true.mpr
      intro i hi
      exact bne_iff_ne.mpr (fun e => off (by subst i;simpa using hi))
    have cover : ∀ j : Fin r, j ∈ remove k b::(a::a::t).map (remove k) := by
      intro j
      obtain ⟨i,ne,rfl⟩ := unskipped k j
      have m := p.mem_iff.mpr (List.mem_finRange i)
      simp only [List.mem_cons,ne,false_or] at m
      rcases m with rfl|rfl|m
      · exact List.mem_cons_self
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,by simp [m],rfl⟩)
    have z : extension (remove k b::(a::a::t).map (remove k)) = 1 := by
      rw [top (by simp;omega),Scalar.full,decide_eq_true cover];rfl
    rw [Setup.eval,if_pos active]
    simp only [Setup.translate,pure,hb,bne_iff_ne,ne_eq,not_false_eq_true,ite_true,
      false_and,ite_false,add_zero,z,and_self]
  · simp [Setup.eval,Setup.translate,pure,hb,ck]

end Br4.Witness

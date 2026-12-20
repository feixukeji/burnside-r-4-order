import FaceWeights

/-! Group combs before and after specializing the generators. Both weights
are tracked on the list including the initial slot. -/
namespace Br4.Face
open Burnside Forms Marks Finset
noncomputable section
variable {A : Type} [Group A] {r n m : ℕ}
set_option maxHeartbeats 1000000

abbrev Duo (r : ℕ) (A : Type) [Group A] := Slot (B r) × Slot A

structure Fits (π : B r →* A) (n m : ℕ) (l : List (Duo r A)) : Prop where
  source : cost (l.map Prod.fst) = n+1
  target : cost (l.map Prod.snd) = m+1
  full : ∀ a : Fin r, ∃ z ∈ l, Br4.erase r a.val z.1.val = 1
  same : ∀ z ∈ l, π z.1.val = z.2.val

variable {π : B r →* A} {l t : List (Duo r A)}

lemma Fits.perm (h : Fits π n m l) (p : t.Perm l) : Fits π n m t := by
  refine ⟨(cost_perm (p.map _)).trans h.source,(cost_perm (p.map _)).trans h.target,?_,
    fun z b => h.same z (p.mem_iff.mp b)⟩
  intro a
  obtain ⟨z,b,k⟩ := h.full a
  exact ⟨z,p.mem_iff.mpr b,k⟩

lemma act_slot_mem {u : Slot A} {s : List (Slot A)} (e : ExpFour A)
    (h : cost (u::s) = n+1) : act Slot.val u.val s ∈ D A n := by
  have k := (applyList e u s).mem
  rw [app_idx,app_value] at k
  rw [cost_cons] at h
  rwa [show u.idx+cost s=n by omega] at k

lemma act_slot_one {I : Type} {f : I → A} (u : A) {s : List I}
    {a : I} (h : a ∈ s) (z : f a = 1) : act f u s = 1 := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp h
  rw [act_append,act_cons,z,show bracket (act f u s) 1=1 by simp [bracket],act_one]

lemma Fits.joint_mem {u : Duo r A} (h : Fits π n m (u::l)) :
    act Slot.val u.1.val (l.map Prod.fst) ∈ joint r := by
  intro j hj
  rw [act_map]
  obtain ⟨z,hz,k⟩ := h.full ⟨j,hj⟩
  rcases List.mem_cons.mp hz with rfl|b
  · change Br4.erase r j z.1.val = 1 at k
    rw [k,act_one]
  exact act_slot_one _ (List.mem_map_of_mem (f:=Prod.fst) b) k

lemma Fits.map_act {u : Duo r A} (h : Fits π n m (u::l)) :
    π (act Slot.val u.1.val (l.map Prod.fst)) =
      act Slot.val u.2.val (l.map Prod.snd) := by
  rw [act_map,h.same u List.mem_cons_self]
  have eq : (l.map Prod.fst).map (π ∘ Slot.val) = (l.map Prod.snd).map Slot.val := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left (fun a ha => h.same a (List.mem_cons_of_mem _ ha))
  simpa only [act,List.foldl_map,id_eq] using congrArg (fun w => act id u.2.val w) eq

lemma cost_add (s t : List (Slot A)) : cost (s++t) = cost s + cost t := by
  simp [cost]

lemma cost_letters (s : List A) : cost (s.map letter) = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [List.map_cons,cost_cons,ih,List.length_cons];simp [letter,Nat.add_comm]

lemma cost_squares (s : List A) : cost (s.map square) = 2*s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [List.map_cons,cost_cons,ih,List.length_cons];simp [square];omega

end
end Br4.Face

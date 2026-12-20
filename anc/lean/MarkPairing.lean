import ChangeRoot

/-! Fixed-point-free cancellation in Section 6. There are two
involutions to consider. One transposes equal colors in a block,
the other switches all paired marks simultaneously. -/
namespace Br4.NextMark
open Burnside Subgroup Finset Plane Tone
noncomputable section
variable {i s : ℕ}
set_option maxHeartbeats 1100000

def tokenOf (P : Chart i) (a : Mark i) := if a=0 then P.val.input else P.val.label a

lemma color_token (P : Chart i) (c : Paint) (a : Mark i) :
    colorOf P c a = c (tokenOf P a) := by
  simp only [colorOf,tokenOf];split <;> rfl

structure Paired (p : Mark i → Fin s) (P : Chart i) where
  mate : Mark i → Mark i
  inv : Function.Involutive mate
  block : ∀ a, p (mate a) = p a
  active : ∃ a, mate a ≠ a
  fixed : ∀ a, mate a = a ↔ tokenOf P a = none
  line : P.val.output = none

structure Symmetry (p : Mark i → Fin s) (P : Chart i) (c : Paint) where
  swap : Mark i → Mark i
  inv : Function.Involutive swap
  label : ∀ a, p (swap a) = p a
  moves : ∃ a, swap a ≠ a
  same : (∀ a, colorOf P c (swap a) = colorOf P c a) ∨
    (∀ a, colorOf P c (swap a) = switch (colorOf P c a))

variable {p : Mark i → Fin s} {P : Chart i}

lemma opp {a b : Token} (u : Env) (ha : a ≠ none) (hb : b ≠ none)
    (ne : color u a ≠ color u b) : color u b = switch (color u a) := by
  obtain ⟨a,rfl⟩ := Option.ne_none_iff_exists'.mp ha
  obtain ⟨b,rfl⟩ := Option.ne_none_iff_exists'.mp hb
  simp only [color_mark] at ne ⊢
  revert ne; cases shade u a <;> cases shade u b <;> decide

lemma Paired.symmetry (h : Paired p P) (u : Env) : Nonempty (Symmetry p P (color u)) := by
  by_cases hit : ∃ a, h.mate a≠a ∧ colorOf P (color u) (h.mate a) = colorOf P (color u) a
  · obtain ⟨a,ne,e⟩ := hit
    let σ := Equiv.swap a (h.mate a)
    have fix {A : Type} (f : Mark i → A) (k : f (h.mate a)=f a) (j : Mark i) : f (σ j) = f j := by
      by_cases g : j=a
      · subst j;simp [σ,k]
      by_cases d : j=h.mate a
      · subst j;simp [σ,k]
      rw [show σ j=j from Equiv.swap_apply_of_ne_of_ne g d]
    exact ⟨⟨σ,Equiv.swap_apply_self _ _,fix p (h.block a),⟨a,by simpa [σ] using ne⟩,
      Or.inl (fix _ e)⟩⟩
  · refine ⟨⟨h.mate,h.inv,h.block,h.active,Or.inr ?_⟩⟩
    intro a
    by_cases e : h.mate a=a
    · rw [e,color_token,(h.fixed a).mp e];rfl
    have m : h.mate (h.mate a) ≠ h.mate a := fun r => e (h.inv.injective r)
    have n : colorOf P (color u) a ≠ colorOf P (color u) (h.mate a) :=
      fun z => hit ⟨a,e,z.symm⟩
    simp only [color_token] at n ⊢
    exact opp u (mt (h.fixed a).mpr e) (mt (h.fixed _).mpr m) n

lemma Symmetry.keeps {c : Paint} (σ : Symmetry p P c) {v : List (Fin s)} {w : Word i}
    (m : w ∈ lifts (List.finRange (i+1)) p v) :
    w.map σ.swap ∈ lifts (List.finRange (i+1)) p v := by
  obtain ⟨q,e⟩ := lifts_iff.mp m
  have n := q.nodup_iff.mpr (List.nodup_finRange _)
  refine lifts_iff.mpr ⟨?_,?_⟩
  · apply (List.perm_ext_iff_of_nodup (n.map σ.inv.injective) (List.nodup_finRange _)).mpr
    intro a
    exact iff_of_true (List.mem_map.mpr ⟨σ.swap a,q.mem_iff.mpr (List.mem_finRange _),σ.inv a⟩)
      (List.mem_finRange _)
  · rw [List.map_map,show p ∘ σ.swap = p from funext σ.label,e]

lemma Symmetry.free {c : Paint} (σ : Symmetry p P c) {v : List (Fin s)} {w : Word i}
    (m : w ∈ lifts (List.finRange (i+1)) p v) : w.map σ.swap ≠ w := by
  intro e
  obtain ⟨a,ne⟩ := σ.moves
  have q := (lifts_iff.mp m).1
  exact ne (List.map_inj_left.mp (e.trans (List.map_id _).symm) a
    (q.mem_iff.mpr (List.mem_finRange _)))

lemma switch_fold (w : W) (a : Tone) :
    (w.map switch).foldl Plane.bracket (switch a) = switch (w.foldl Plane.bracket a) := by
  have e (u v : Tone) : Plane.bracket (switch u) (switch v) = switch (Plane.bracket u v) := by
    cases u <;> cases v <;> rfl
  induction w generalizing a with
  | nil => rfl
  | cons j t ih => rw [List.map_cons,List.foldl_cons,List.foldl_cons,e,ih]

lemma Symmetry.invariant {u : Env} (σ : Symmetry p P (color u)) (line : P.val.output=none)
    (w : Word i) : combValue P (color u) (w.map σ.swap) = combValue P (color u) w := by
  cases w with
  | nil => rfl
  | cons a w =>
    rw [List.map_cons,combValue,combValue,state,state,List.map_map]
    rcases σ.same with e|e
    · rw [show colorOf P (color u) ∘ σ.swap = colorOf P (color u) from funext e,e]
    have k (v : Tone) : dot (switch v) axis=dot v axis := by cases v <;> rfl
    rw [show colorOf P (color u) ∘ σ.swap = switch ∘ colorOf P (color u) from funext e,
      ←List.map_map,e,switch_fold,line,color_axis,k]

theorem Paired.zero (h : Paired p P) (u : Env) (v : List (Fin s)) :
    (∑ w ∈ lifts (List.finRange (i+1)) p v, combValue P (color u) w) = 0 := by
  obtain ⟨σ⟩ := h.symmetry u
  apply sum_involution (fun w _ => w.map σ.swap)
  · intro w _;rw [σ.invariant h.line,CharTwo.add_self_eq_zero]
  · exact fun _ m _ => σ.free m
  · intro w _
    rw [List.map_map,show σ.swap ∘ σ.swap = id from funext σ.inv,List.map_id]
  · exact fun _ m => σ.keeps m

end
end Br4.NextMark

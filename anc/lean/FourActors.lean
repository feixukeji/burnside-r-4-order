import GapShort

/-! The four-occurrence lemma in the quotient by the Engel ideal.
No hypothesis on the rank or the dimension of a color space is used. -/
namespace Br4.Forms
open Burnside Graded
open scoped Classical
universe u
variable {A : Type u} {C : Type*} [Group A] [CommGroup C]
variable {e : ExpFour A} {x : A} {m : ℕ}
local notation "X" => letter x
set_option maxHeartbeats 1000000

lemma gaps_zero (H : Short e x m C) (F : Form A C) (u : Slot A)
    (p q r : W A) (h : p.length+q.length+r.length+4 ≤ m) : gaps e F u x p q r=1 := by
  by_cases a : p=[]
  · subst p
    by_cases b : q=[]
    · subst q;exact cube_zero e F u x _
    by_cases c : r=[]
    · subst r;exact middle H F u q (by simp at h;omega)
    rw [join_right H F u [] b c h]
    exact middle H F u _ (by simp at h ⊢;omega)
  by_cases b : q=[]
  · subst q
    by_cases c : r=[]
    · subst r
      unfold gaps
      rw [Form.read_cons,Form.read_append]
      exact cube_zero e F _ _ []
    rw [join_double H F u a c (by simp at h;omega)]
    exact middle H F u _ (by simp at h ⊢;omega)
  rw [join_left H F u _ a b h]
  by_cases c : r=[]
  · subst r;exact middle H F u _ (by simp at h ⊢;omega)
  rw [join_right H F u [] (by simp [a]) c (by simp;omega)]
  exact middle H F u _ (by simp;omega)

lemma extract_two {I : Type*} [DecidableEq I] (a : I) (l : List I) (h : 2 ≤ l.count a) :
    ∃ p q r, l = p ++ (a :: (q ++ (a :: r))) := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (List.count_pos_iff.mp (by omega : 0 < l.count a))
  rw [List.count_append,List.count_cons_self] at h
  by_cases b : 0 < s.count a
  · obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp (List.count_pos_iff.mp b)
    exact ⟨p,q,t,by simp⟩
  · obtain ⟨q,r,rfl⟩ := List.mem_iff_append.mp (List.count_pos_iff.mp (by omega : 0 < t.count a))
    exact ⟨s,q,r,rfl⟩

lemma four_read (e : ExpFour A) (x : A) (F : Form A C) (u : Slot A) (l : W A)
    (h : 4 ≤ l.count (letter x)) : F.read e u l = 1 := by
  generalize len : l.length=m
  induction m using Nat.strong_induction_on generalizing F u l with
  | h m ih =>
    have small : Short e x m C := fun f v w hw hn => ih _ hw f v w hn rfl
    cases l with
    | nil => simp at h
    | cons a t =>
      rw [List.length_cons] at len
      by_cases eq : a=(letter x)
      · subst a
        rw [List.count_cons_self] at h
        have tne : t ≠ [] := fun ht => by simp [ht] at h
        obtain ⟨s,b,rfl⟩ := last_split tne
        by_cases eb : b=(letter x)
        · subst b
          simp only [List.count_append,List.count_cons_self,List.count_nil] at h
          obtain ⟨p,q,r,rfl⟩ := extract_two (letter x) s (by omega)
          have z := gaps_zero small F u p q r (by simp at len;omega)
          simpa only [gaps,List.append_assoc,List.cons_append] using z
        · apply tail_drop small F u ((letter x)::s) b
          · simp at len ⊢;omega
          · simp [eb] at h ⊢;omega
      · apply head_drop small F u t a len.le
        simpa [List.count_cons,eq] using h

theorem four_slots (e : ExpFour A) (x : A) (u : Slot A) (l : W A)
    (h : 4 ≤ l.count (letter x)) :
    Engel.In A (u.idx + cost l) (Marks.act Slot.val u.val l) := by
  have m := (applyList e u l).mem
  rw [app_idx,app_value] at m
  apply separate e m
  intro T inst F
  rw [←read_idx e F u l rfl]
  exact four_read e x F u l h

end Br4.Forms

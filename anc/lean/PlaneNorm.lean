import PlaneExchange

/-! Uniform vanishing of the paired color evaluation on a full
cubic. Once no internal pair and no two unselected positions remain,
there can be at most five actors. -/
namespace Br4.Plane
open Tone Finset
variable {s : Env} {l : Seq} {x y : Token}
set_option maxHeartbeats 800000

lemma duplicate_front (h : ¬l.Nodup) : ∃ a w, (a::a::w).Perm l := by
  rw [List.nodup_iff_count_le_one] at h
  push Not at h
  obtain ⟨a,ha⟩ := h
  refine ⟨a,_,List.cons_perm_iff_perm_erase.mpr
    ⟨List.count_pos_iff.mp (by omega),List.cons_perm_iff_perm_erase.mpr
      ⟨List.count_pos_iff.mp ?_,List.Perm.refl _⟩⟩⟩
  rw [List.count_erase_self];omega

lemma repeat_axis (g : Good s (x::y::l)) (h : ¬l.Nodup) :
    ∃ w, (none::none::w).Perm l := by
  obtain ⟨a,w,p⟩ := duplicate_front h
  cases a with
  | none => exact ⟨_,p⟩
  | some a =>
    have q := ((p.cons y).cons x).trans (List.Perm.refl _)
    have z := (g.perm q).perm (move_two [x,y] w (some a) (some a)).symm
    exact absurd List.mem_cons_self z.fresh

def reserved : Seq := [none,some (0,false),some (0,true)]
lemma in_reserved {a : Mark} (h : a.1=0) : some a ∈ reserved := by
  obtain ⟨i,b⟩ := a
  change i=0 at h
  subst i;cases b <;> simp [reserved]

lemma limit (h : Good s (x::y::l)) (nd : l.Nodup)
    (off : ¬∃ a : Mark, a.1 ≠ 0 ∧ some a ∈ l ∧ some (mate a) ∈ l) :
    l.length ≤ 5 ∧ (5 ≤ l.length → s.Nonempty) := by
  have reach : l ⊆ (x.map mate)::(y.map mate)::reserved := by
    intro z hz
    cases z with
    | none => simp [reserved]
    | some a =>
      by_cases p : a.1=0
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (in_reserved p))
      have e := h.both a (by simp [hz])
      rcases List.mem_cons.mp e with e|k
      · rw [←e];simp
      rcases List.mem_cons.mp k with e|k
      · rw [←e];simp
      exact (off ⟨a,p,hz,k⟩).elim
  refine ⟨(nd.subperm reach).length_le,?_⟩
  intro tall
  by_contra em
  have tiny : l ⊆ reserved := by
    intro z hz
    cases z with
    | none => exact List.mem_cons_self
    | some a =>
      apply in_reserved
      by_contra ne
      exact em ⟨_,h.active a (by simp [hz]) ne⟩
  have c : l.length ≤ 3 := (nd.subperm tiny).length_le
  omega

lemma descend (n : ℕ) (ih : Shorter n) (len : l.length=n)
    (h : Good s (x::y::l)) : value s x y l = 0 := by
  by_cases small : l.length ≤ 4
  · exact short_zero small
  have step (v : Seq) (p : v.Perm l) : value s x y l = value s x y v :=
    reorder ih p.symm [] len h
  by_cases nd : l.Nodup
  case neg =>
    obtain ⟨u,p⟩ := repeat_axis h nd
    have eq := p.length_eq
    rw [step _ p,drop_axis]
    have g := h.perm ((p.cons y).cons x)
    have a := g.perm (List.perm_middle (l₁:=[x,y]) (a:=none) (l₂:=none::u)).symm
    apply ih
    · simp only [List.length_cons] at eq ⊢;omega
    · exact none_ok.mp a
  by_cases pair : ∃ a : Mark, a.1 ≠ 0 ∧ some a ∈ l ∧ some (mate a) ∈ l
  · obtain ⟨a,ne,m,k⟩ := pair
    obtain ⟨t,p⟩ := order_pair m k (mate_ne _).symm
    have eq := p.length_eq
    have g := h.perm ((p.cons y).cons x)
    rw [step _ p,drop_pair ne g]
    have z := erase_active (g.perm (move_two [x,y] t _ _).symm)
    apply ih
    · simp only [List.length_cons] at eq ⊢;omega
    · exact (none_ok.mpr z).perm (List.perm_middle (l₁:=[x,y]))
  obtain ⟨m,k⟩ := limit h nd pair
  exact five_zero h (k (by omega)) (by omega)

theorem paired_zero (h : Good s (x::y::l)) : value s x y l = 0 := by
  generalize eq : l.length=n
  induction n using Nat.strong_induction_on generalizing s x y l with
  | h n ih =>
    apply descend n _ eq h
    exact fun s x y l ht k => ih _ ht k rfl

end Br4.Plane

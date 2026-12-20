import EndLift

/-! Each unordered pair occurs once in wedge. Summing the two
orientations gives a quantity independent of the ordering. -/
namespace Br4.Plane
open Tone
variable {J : Type} {s l : List J} {f g : J → J → F}

def wedge : List J → (J → J → F) → F
 | [],_ => 0
 | a::s,f => (s.map (f a)).sum + wedge s f

def sym (f : J → J → F) (a b : J) := f a b + f b a
def both (s : List J) (f : J → J → F) := wedge s (sym f)

lemma wedge_add (s : List J) (f g : J → J → F) :
    wedge s (fun a b => f a b + g a b) = wedge s f + wedge s g := by
  induction s with
  | nil => simp [wedge]
  | cons a l ih =>
    rw [wedge,wedge,wedge,ih,List.sum_map_add]; ac_rfl

lemma wedge_eq (h : s.Nodup) (m : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → f a b = g a b) :
    wedge s f = wedge s g := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have r := List.nodup_cons.mp h
    have eq : s.map (f a) = s.map (g a) := List.map_congr_left (fun b hb =>
      m a (by simp) b (by simp [hb]) (fun e => r.1 (e.symm ▸ hb)))
    rw [wedge,wedge,eq,ih r.2 (fun i hi j hj => m i (by simp [hi]) j (by simp [hj]))]

lemma wedge_zero (s : List J) : wedge s (fun _ _ => 0) = 0 := by
  induction s with
  | nil => rfl
  | cons a l ih => simp [wedge,ih]

lemma both_eq (h : s.Nodup) (m : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → f a b = g a b) :
    both s f = both s g :=
  wedge_eq h (fun a ha b hb ne => congrArg₂ (·+·) (m a ha b hb ne) (m b hb a ha ne.symm))

lemma both_zero (s : List J) : both s (fun _ _ => 0) = 0 := by
  exact wedge_zero s

lemma both_perm (q : s.Perm l) (f : J → J → F) : both s f = both l f := by
  unfold both
  induction q with
  | nil => rfl
  | cons a q ih => rw [wedge,wedge,ih,(q.map _).sum_eq]
  | swap a b l =>
    simp only [wedge,List.map_cons,List.sum_cons,sym]
    ac_rfl
  | trans _ _ h k => exact h.trans k

lemma both_cancel {a b : J} (nd : s.Nodup) (ab : f a b = f b a)
    (eq : ∀ i ∈ s, sym f a i = sym f b i)
    (zz : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j = 0) : both (a::b::s) f = 0 := by
  have z : both s f = 0 := (both_eq nd zz).trans (both_zero _)
  have m : s.map (sym f a) = s.map (sym f b) := List.map_congr_left eq
  have g : sym f a b = 0 := by rw [sym,ab,CharTwo.add_self_eq_zero]
  unfold both at *
  rw [wedge,wedge,List.map_cons,List.sum_cons,g,zero_add,m,z,add_zero,CharTwo.add_self_eq_zero]

end Br4.Plane

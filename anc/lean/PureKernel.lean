import TopColors

/-! The path test kills the kernel under arbitrary group substitutions into ordinary and square slots. Multilinearity and positive generation suffice for the all-ordinary case. -/
namespace Br4.NextMark
open Burnside Lists Forms Plane
noncomputable section
variable {i s : ℕ} {I : Type} {l w : List I} {v : LV.V I}
set_option maxHeartbeats 1100000

variable (hi : 4≤ i) (P : Chart i) {n : ℕ}

lemma from_letters (f : B n → F) (add : ∀ a b, f (a*b)=f a+f b)
    (base : ∀ j, f (x j)=0) (v : B n) : f v=0 := by
  have m : v∈Subgroup.closure (Set.range (x (d:=n))) := by rw [generated];exact Subgroup.mem_top _
  apply generate_positive (law _) (fun v => f v=0) _ _ _ m
  · rintro _ ⟨j,rfl⟩;exact base _
  · have t := add 1 1
    rw [one_mul,LV.two] at t;exact t
  intro a b _ _ h k;rw [add,h,k,zero_add]

theorem arbitrary_letters (nd : l.Nodup) (m : v∈LV.Q l) (b : B (i+1))
    (f : I → Slot (B (i+1))) (h : ∀ j∈l, ∃ c, f j=letter c) :
    Fold.read (law _) (Polar.onTop hi (read hi P)) (letter b) f v=0 := by
  classical
  let G := Polar.onTop hi (read hi P)
  refine from_letters (fun b => Fold.read (law _) G (letter b) f v)
    (fun _ _ => Fold.root_mul _ _ _ _ _ _) ?_ b
  intro a
  suffices t : ∀ (w : List I) (f : I → Slot (B (i+1))), w ⊆ l →
      (∀ j∈l, ∃ c, f j=letter c) → (∀ j∈l, j∉w → ∃ c, f j=letter (x c)) →
      Fold.read (law _) G (letter (x a)) f v=0 from
    t l f (List.Subset.refl _) h (fun _ a b => (b a).elim)
  intro w
  induction w with
  | nil =>
    intro f _ _ k
    have good (j : I) : ∃ c : Fin (i+1), j∈l → f j=letter (x c) := by
      by_cases m : j∈l
      · obtain ⟨c,t⟩ := k j m (by simp)
        exact ⟨c,fun _ => t⟩
      exact ⟨0,fun t => (m t).elim⟩
    choose r hr using good
    refine Eq.trans (Fold.read_eq _ _ m.1 (g:=letter ∘ x ∘ r) ?_) (onTop_Q hi P a r m)
    exact hr
  | cons j w ih =>
    intro f sub m₁ k
    have hit := sub (List.mem_cons_self (a:=j))
    obtain ⟨z,t⟩ := m₁ j hit
    let r := fun b => Fold.read (law _) G (letter (x a)) (Fold.assign f j (letter b)) v
    have step : ∀ b, r (x b)=0 := by
      intro b
      refine ih _ (fun _ e => sub (List.mem_cons_of_mem _ e)) ?_ ?_
      · intro a h
        by_cases g : a=j
        · subst a;exact ⟨_,Fold.assign_self ..⟩
        simpa only [Fold.assign,if_neg g] using m₁ a h
      intro a h t
      by_cases g : a=j
      · subst a;exact ⟨_,Fold.assign_self ..⟩
      simpa only [Fold.assign,if_neg g] using k a h (by simp [g,t])
    have d := from_letters r (fun _ _ => Fold.actor_mul _ _ _ _ _ _ nd hit m.1) step z
    unfold r at d
    rwa [←t,Fold.at_original] at d

def Pure (u : Slot (B (i+1))) := ∃ a, u=letter a ∨ u=square a
theorem pure_Q (nd : l.Nodup) (big : 4≤l.length) (m : v∈LV.Q l)
    {t : Slot (B (i+1))} {f : I → Slot (B (i+1))}
    (p : Pure t) (q : ∀ j∈l, Pure (f j)) :
    Fold.read (law _) (Polar.onTop hi (read hi P)) t f v=0 := by
  obtain ⟨a,rfl|rfl⟩ := p
  · by_cases k : ∃ j∈l, ∃ b, f j=square b
    · obtain ⟨j,g,b,e⟩ := k
      exact Fold.square_Q _ _ _ e nd g big m
    apply arbitrary_letters _ _ nd m
    intro j h
    obtain ⟨b,t|t⟩ := q j h
    · exact ⟨_,t⟩
    exact (k ⟨j,h,_,t⟩).elim
  exact Fold.root_Q _ _ _ _ nd big m

end
end Br4.NextMark

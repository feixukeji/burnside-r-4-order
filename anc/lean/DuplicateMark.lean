import PureKernel

/-! The diagonal function on a distinguished double is additive. Its value at each mark is zero in the marked quotient, so it vanishes on the whole group. -/
namespace Br4.NextMark
open Burnside Lists Forms Plane
noncomputable section
variable {i s : ℕ} {I : Type} {l w : List I} {v : LV.V I}
set_option maxHeartbeats 1100000

open Subgroup
variable {a b : I} [DecidableEq I]

lemma two_marks {j : Fin s} (u : B s) (f : I → B s)
    (p : f a=x j) (q : f b=x j) (d : LV.Pair a b l) :
    Marks.mark s (Marks.act f u l)=1 := by
  have run (r t o : List I) {a b : I} (p : f a=x j) (q : f b=x j) :
      Marks.mark s (Marks.act f u (r++a::(t++b::o)))=1 := by
    have z : x j ∈ Marks.normalGen j := subset_normalClosure (Set.mem_singleton _)
    rw [Marks.act_append,Marks.act_cons,Marks.act_append,Marks.act_cons,p,q,Marks.act_map]
    have k := Marks.act_mem (Marks.bracket_right (Marks.act f u r) z) f t
    have n := Marks.commute_of_squares (Marks.mark_square j k) (Marks.mark_square j z)
      (by rw [←map_mul];exact Marks.mark_square j ((Marks.normalGen j).mul_mem k z))
    rw [br_map,(br_one _ _).mpr n,Marks.act_one]
  obtain ⟨r,t,o,m,g|g⟩ := d.both_orders (.refl _)
  · rw [g];exact run r t o p q
  rw [LV.tau_layout d m] at g
  rw [g];exact run r t o q p

lemma doubled_atom (h : 4≤ i) (ψ : Marks.multilinear (i+1) →* Multiplicative F)
    (d : LV.Pair a b l) (m : v∈LV.words l) (u : Slot (B (i+1))) {f : I → Slot (B (i+1))}
    {j : Fin (i+1)} (p : f a=letter (x j)) (q : f b=letter (x j)) :
    Fold.read (law _) (Polar.onTop h ψ) u f v=0 := by
  refine LV.zero_on m ?_
  intro w k
  rw [Fold.read_wt]
  apply onTop_zero
  simp only [Marks.act,List.foldl_map]
  exact two_marks (j:=j) u.val (Slot.val ∘ f) (by simp [p,letter]) (by simp [q,letter]) (d.order k)

theorem doubled_zero (h : 4≤ i) (P : Chart i) (d : LV.TwoNew a b l)
    (big : 2≤l.length) (m : v∈LV.words (a::b::l)) (q : LV.diff a b v∈LV.Q (a::b::l))
    {u : Slot (B (i+1))} (u₀ : Pure u) {f : I → Slot (B (i+1))}
    (f₀ : ∀ j∈l, Pure (f j)) {t : B (i+1)} (e₁ : f a=letter t) (e₂ : f b=letter t) :
    Fold.read (law _) (Polar.onTop h (read h P)) u f v=0 := by
  let G := Polar.onTop h (read h P)
  let r := fun x => Fold.read (law _) G u (Fold.twice f a b x x) v
  have eq (x y) : r (x*y)=r x+r y := by
    unfold r
    rw [Fold.twice_mul _ _ _ _ _ _ d.pair m,pure_Q h P d.clean (by simp;omega) q u₀,add_zero]
    intro j k
    rcases List.mem_cons.mp k with b|k
    · subst j;exact ⟨x,.inl (by simp [Fold.twice,Fold.assign,d.pair.ne])⟩
    rcases List.mem_cons.mp k with b|k
    · subst j;exact ⟨y,.inl (by simp [Fold.twice])⟩
    obtain ⟨u,w⟩ := d.apart _ k
    simpa only [Fold.twice,Fold.assign,if_neg u,if_neg w] using f₀ _ k
  have base (j : Mark i) : r (x j)=0 := by
    apply doubled_atom h (read h P) d.pair m u (j:=j)
    · simp [Fold.twice,Fold.assign,d.pair.ne]
    · simp [Fold.twice]
  have n := from_letters r eq base t
  have k : Fold.twice f a b t t=f := by
    rw [Fold.twice,show Fold.assign f a (letter t)=f from e₁ ▸ Fold.at_original f a]
    rw [←e₂,Fold.at_original]
  unfold r at n
  rwa [k] at n

end
end Br4.NextMark

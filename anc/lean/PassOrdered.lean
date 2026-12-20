import PassReading

/-! Evaluation of the extra-mark test before passage through the Engel quotient. The double assigned to the selected singleton is replaced by an ordered two-letter segment. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {i s : ℕ}
set_option maxHeartbeats 1100000

variable (hi : 3≤ i) (μ : Mark (i+1) → Fin s) (P : Chart (i+1))
def capture (a : B s) :=
  (read (by omega) P (component (i+1) (Polar.expand μ a))).toAdd

lemma capture_at {c : Fin s} {a b : Mark (i+1)} (fib : Polar.fiber μ c=[a,b])
    {u : Slot (B s)} {l t : List (Slot (B s))}
    (off : ∀ v∈u::(l++t), other c v)
    (wt : u.idx+cost (l++letter (x c)::t)=i) :
    capture hi μ P (feed u.val (l++letter (x c)::t)) =
      Fold.value (law _) (sample hi P) (Fold.raised (Polar.expand μ) u)
        (l.map (Fold.raised (Polar.expand μ)) ++ letter (x a)::letter (x b)::t.map (Fold.raised (Polar.expand μ))) := by
  let z := applyList (law s) u l
  let w := Fold.raised (Polar.expand μ) z
  let T := t.map (Fold.raised (Polar.expand μ))
  have za : z.val=feed u.val l := app_value _ _ _
  have z₁ : w.idx=u.idx+cost l := app_idx (law s) _ _
  have d : w.idx+1+cost T=i := by
    rw [cost_append,cost_cons,show (letter (x c)).idx=0 from rfl] at wt
    rw [z₁,cost_raised];omega
  have ne : a≠b := by
    have m : (Polar.fiber μ c).Nodup := (List.nodup_finRange _).filter _
    rw [fib] at m;simpa using m
  have o : ∀ j, j=a ∨ j=b → ∀ v∈w::T, avoids j v := by
    intro j p
    have m := (Polar.fiber_iff μ c j).mp (by simpa [fib] using p)
    intro v g
    rcases List.mem_cons.mp g with eq|hit
    · subst v
      exact other_prefix (fun x k => off _ ((List.cons_subset_cons u (List.subset_append_left l t)) k)) m
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp hit
    exact (off _ (by simp [h])).fixed m
  rw [Fold.appendValue,←raised_apply]
  have n : Polar.expand μ (x c)=x a*x b := by simp [Polar.expand,lift_x,fib]
  rw [capture,feed_append,feed_cons,←za,show (letter (x c)).val=x c from rfl,feed_raised,
    br_map,n]
  change (read (by omega) P (component (i+1) (feed (bracket w.val (x a*x b)) T))).toAdd =
    Fold.value (law _) (sample hi P) w (letter (x a)::letter (x b)::T)
  rw [ordered_mark (by omega) w T a b ne d o,on_top hi P _ _
    (by rw [cost_cons,cost_cons];simp only [letter];omega)]
  rfl

variable {hi μ P}
lemma sampled_at {t : Paired μ P} (k : Polar.Pass hi t) (onto : Function.Surjective μ)
    {u : Slot (B s)} {L : List (Slot (B s))} (d : u.idx+cost L=i) :
    Fold.value (law s) (sampled k) u L=capture hi μ P (feed u.val L) :=
  on_actual k onto u L d

end
end Br4.NextMark

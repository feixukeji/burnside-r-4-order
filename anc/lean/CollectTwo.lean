import ExtraPrecision

/-! With exactly two marks for the extra actor, only the two actions in the prescribed order survive projection. All other slots may have arbitrary positive degrees. -/
namespace Br4.NextMark
open Burnside Forms
noncomputable section
variable {i r s : ℕ}
set_option maxHeartbeats 1100000

variable {k : ℕ}
lemma extraction_fixed {j : Fin r} {v : B r} (h : Br4.erase r j.val v=v) (k : ℕ) :
    Br4.erase r j.val (extract r k v) = extract r k v := by
  induction k with
  | zero => exact h
  | succ k ih => rw [extract,map_mul,map_inv,del_comm,ih]

lemma component_miss {j : Fin (i+1)} {v : B (i+1)} (h : Br4.erase _ j.val v=v) :
    component i v=1 := by
  have t := (extraction_fixed h (i+1)).symm.trans (land (i+1) _ v j.val j.isLt)
  apply Subtype.ext;apply Subtype.ext
  change q (i+1) (extract (i+1) (i+1) v)=1
  rw [t,map_one]

lemma component_product (hi : 1≤ i) {a b c u : B (i+2)}
    (m : a∈L (B (i+2)) i) (n : b∈L (B (i+2)) i) (p : c∈L (B (i+2)) i)
    (g : q (i+2) u=q (i+2) a * q (i+2) b * q (i+2) c) :
    component (i+1) u=component (i+1) a * component (i+1) b * component (i+1) c := by
  rw [←map_mul,←map_mul] at g
  have b₀ : Marks.mark (i+2) u=Marks.mark (i+2) (a*b*c) := congrArg (Marks.toMarked (i+2)) g
  rw [component_congr (by omega) b₀]
  apply Subtype.ext;apply Subtype.ext
  change q (i+2) (extract (i+2) (i+2) (a*b*c)) = q (i+2) (extract (i+2) (i+2) a) * q (i+2) (extract (i+2) (i+2) b) *
    q (i+2) (extract (i+2) (i+2) c)
  rw [extract_mul hi _ ((L _ _).mul_mem m n) p,extract_mul hi _ m n]

def avoids (j : Fin r) (u : Slot (B r)) := Br4.erase r j.val u.val=u.val
lemma erase_feed (j : Fin r) (t : List (Slot (B r))) (a : B r)
    (m : Br4.erase r j.val a=a) (h : ∀ x∈t, avoids j x) :
    Br4.erase r j.val (feed a t)=feed a t := by
  induction t generalizing a with
  | nil => exact m
  | cons c t ih =>
    rw [feed_cons]
    refine ih _ ?_ (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    rw [br_map,m,show Br4.erase r j.val c.val=c.val from h _ List.mem_cons_self]

lemma ordered_mark (hi : 2≤ i) (a : Slot (B (i+2))) (t : List (Slot (B (i+2))))
    (x₀ x₁ : Fin (i+2)) (ne : x₀≠x₁)
    (d : a.idx+1+cost t=i) (off : ∀ j, j=x₀ ∨ j=x₁ → ∀ v∈a::t, avoids j v) :
    component (i+1) (feed (bracket a.val (x x₀ * x x₁)) t) =
    component (i+1) (feed (bracket (bracket a.val (x x₀)) (x x₁)) t) := by
  have w := feed_split (law _) a.mem (x x₀) (x x₁) t
  dsimp only at w
  rw [d] at w
  have m (b : B (i+2)) : feed (bracket a.val b) t ∈ L (B (i+2)) i := by
    have t₀ := feed_mem (law _) (D_br (law _) a.mem (Graded.zero b)) t
    rw [show a.idx+0+1+cost t=i from d] at t₀
    exact Graded.toL t₀ hi
  have c : feed (bracket (bracket a.val (x x₀)) (x x₁)) t ∈ L (B (i+2)) i := by
    have r := D_br (law _) a.mem (Graded.zero (x x₀))
    have n := feed_mem (law _) (D_br (law _) r (Graded.zero (x x₁))) t
    exact down (Graded.toL n (by omega)) (by omega)
  have k {j y : Fin (i+2)} (p : j=x₀ ∨ j=x₁) (g : y≠j) :
      component (i+1) (feed (bracket a.val (x y)) t)=1 := by
    apply component_miss (j:=j)
    apply erase_feed
    · rw [br_map,show Br4.erase _ j.val a.val=a.val from off j p a List.mem_cons_self]
      simp [Br4.erase,Fin.ext_iff.mpr.mt g]
    exact fun x hx => off j p _ (List.mem_cons_of_mem _ hx)
  rw [component_product (by omega) (m _) (m _) c w,k (.inl rfl) ne.symm,k (.inr rfl) ne,
    one_mul,one_mul]

end
end Br4.NextMark

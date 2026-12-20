import AfterTriple

/-! After quotienting by values from invisible differences, any nonempty number of blocks leaves at most b_m dimensions at odd m. -/
namespace Br4.LV
open Submodule Module
noncomputable section
variable {I C : Type} [DecidableEq I] [AddCommGroup C] [Module F C]
variable {x y z a b' : I} {l w s t : List I} {v : V I} {g : V I →ₗ[F] C}
set_option maxHeartbeats 1100000

variable {p : Blocks I}

theorem Vanishes.rank (h : (wide p l).Nodup)
    (k : Cancels g (pairs p) l) (big : 2≤l.length+p.length) (ne : p≠[])
    (even : l.length%2=0) (m : Vanishes g p l) :
    finrank F ↥((words (narrow p l)).map g) ≤ Br4.b (l.length+1) := by
  induction p generalizing g with
  | nil => contradiction
  | cons j p ih =>
    rcases j with ⟨a,b,c⟩
    have z : Cancel a c (a::c::narrow p l) g := k _ _ List.mem_cons_self
    cases p with
    | nil =>
      have q : 2≤l.length := by simp at big;omega
      exact m.last h z q even
    | cons j p =>
      rcases j with ⟨d,e,f⟩
      have t : Cancel d f (a::c::d::f::narrow p l) g := k _ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      by_cases u : 2≤l.length+((d,e,f)::p).length
      · have n : ((d,e,f)::p) ≠ [] := by simp
        have a₁ : 3≤(pack (pairs ((d,e,f)::p)) l).length := by
          rw [pack_len,pairs,List.length_map,List.length_cons]
          rw [List.length_cons] at u;omega
        exact (finrank_mono (z.remove t)).trans
          (ih h.tail.tail.tail (k.tail a₁) u n (m.tail h n))
      rw [List.length_cons] at u
      have a₁ : p=[] := List.length_eq_zero_iff.mp (by omega)
      have b₁ : l=[] := List.length_eq_zero_iff.mp (by omega)
      subst p l
      exact m.zero h k

theorem Vanishes.no_actor (h : (wide p []).Nodup) (k : Cancels g (pairs p) [])
    (big : 2≤p.length) (m : Vanishes g p []) :
    (words (narrow p [])).map g = ⊥ := by
  have b := m.rank h k (by simpa) (by rintro rfl;contradiction) rfl
  rw [show Br4.b (([] : List I).length+1) = 0 from rfl] at b
  exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero b)

end
end Br4.LV

import SquareRelation

/-! A reading with any square slot factors through path tests in
arity at least five. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l : List I} {x : I} {v : V I} {a : A} {f : I → Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C) (u : Slot A)
set_option maxHeartbeats 1000000

theorem square_Q (p : f x=square a) (nd : l.Nodup) (m : x∈l)
    (big : 4≤l.length) (g : v ∈ Q l) : read e G u f v=0 := by
  classical
  let r : Option I → Slot A := fun i => Option.elim i (letter a) (assign f x (letter a))
  have k : Insertion (some x) none (l.map some) :=
    ⟨nd.map (Option.some_injective _),List.mem_map_of_mem m,by simp⟩
  have h := rename_Q g some
  have px : r (some x)=letter a := assign_self ..
  have b := join_hidden e G u k px (show r none=letter a from rfl)
    (by simpa) h
  rw [join_read e G u k px rfl (Q_sub _ h),read_rename] at b
  refine Eq.trans (read_eq e G g.1 ?_) b
  intro i _
  by_cases hi : i=x
  · subst i;simpa using p
  simp [r,assign,hi]

theorem root_Q (f : I → Slot A) (a : A) (nd : l.Nodup)
    (big : 4≤l.length) (g : v ∈ Q l) : read e G (square a) f v=0 := by
  classical
  obtain ⟨z,mz⟩ := List.exists_mem_of_ne_nil l (by rintro rfl;contradiction)
  rw [reroot e G f _ nd mz g.1]
  exact square_Q e G _ (assign_self ..) nd mz big (rot_Q nd mz g)

end
end Br4.Fold

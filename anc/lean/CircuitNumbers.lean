import StageFormula

/-! The second matching on the active pairs forms one cycle. For any nonempty orientation set, its least index forces equal colors in a nondistinguished block. -/
namespace Br4.NextMark
open Plane Finset
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000

abbrev Endpoints (n : ℕ) := Fin (n+1) × Bool

/-- The left endpoint has index j. The right one has the next index;
at the distinguished last letter it has index zero. -/
def edgeTag (a : Endpoints n) : Plane.Mark :=
  (if a.2 then if a.1.val = n then 0 else a.1.val+1 else a.1.val, a.2)

lemma edge_inj : Function.Injective (edgeTag (n:=n)) := by
  rintro ⟨j,b⟩ ⟨k,c⟩ eq
  simp only [edgeTag,Prod.mk.injEq] at eq
  obtain ⟨h,rfl⟩ := eq
  congr 1
  split_ifs at h <;> omega

lemma edge_bound (a : Endpoints n) : (edgeTag a).1≤n := by
  simp only [edgeTag]
  split_ifs <;> omega

lemma edge_onto (m : Plane.Mark) (h : m.1≤n) : ∃ a : Endpoints n, edgeTag a=m := by
  rcases m with ⟨j,b⟩
  change j≤n at h
  cases b with
  | false => exact ⟨(⟨j,by omega⟩,false),by simp [edgeTag]⟩
  | true =>
    cases j with
    | zero => exact ⟨(Fin.last n,true),by simp [edgeTag]⟩
    | succ j => exact ⟨(⟨j,by omega⟩,true),by simp [edgeTag,show j≠n by omega]⟩

def freeEdges (n : ℕ) := (Finset.range (n+1)).erase 0

lemma broken_edge {u : Env} (m : u∈(freeEdges n).powerset) (ne : u≠∅) :
    ∃ j : Fin (n+1), j≠Fin.last n ∧
      color u (some (edgeTag (j,false)))=color u (some (edgeTag (j,true))) := by
  have k := nonempty_iff_ne_empty.mpr ne
  let a := u.min' k
  have hit : a∈u := min'_mem _ _
  obtain ⟨z,h⟩ := mem_erase.mp (mem_powerset.mp m hit)
  have b := mem_range.mp h
  let j : Fin (n+1) := ⟨a-1,by omega⟩
  have off : j.val∉u := fun hj => (show j.val<a from by unfold j;simp;omega).not_ge (min'_le _ _ hj)
  have g : j.val≠n := by unfold j;simp;omega
  have t : j.val+1=a := by unfold j;simp;omega
  exact ⟨j,by intro e;rw [e,Fin.val_last] at g;contradiction,
    by simp [edgeTag,shade,g,t,hit,off]⟩

end
end Br4.NextMark

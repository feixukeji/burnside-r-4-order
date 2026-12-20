import BothPairs
import DetectCap

/-! Contracting two actors at opposite ends gives the closed
column. When the shorter arity is even this detects the exterior
term, so the whole kernel of contraction is J modulo relations. -/
namespace Br4.LV
open Plane
open Plane.Tone (axis)
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l w : List I} {v : V I}
set_option maxHeartbeats 1000000

lemma TwoNew.trace_outer (h : TwoNew x y l) :
    h.fresh.trace (column _ (x::l++[y])) = closedColumn l := by
  funext d
  rw [h.fresh.trace_col (h.pair.end_order (.refl _))]
  apply congrArg Multiplicative.ofAdd
  apply Finset.sum_congr rfl
  intro i _
  let P := d.val
  let c := color i
  have eq (u out : Tone) : withPair x y P (x::l++[y]) u out c =
      cap (c P.input) (c P.output) (l.map (c ∘ P.label)) u out := by
    have e : l.map (insertColors x y (c ∘ P.label) u out) = l.map (c ∘ P.label) := by
      apply List.map_congr_left
      intro r hr
      simp [insertColors,(h.apart r hr).1,(h.apart r hr).2]
    rw [withPair,List.map_append,List.map_cons,List.map_singleton,e,
      show insertColors x y (c ∘ P.label) u out x=u by simp [insertColors],
      show insertColors x y (c ∘ P.label) u out y=out by simp [insertColors,h.pair.ne.symm],
      comb_append];rfl
  change traceAt x y P (x::l++[y]) c = closeAt P l c
  simp only [traceAt,eq,closeAt,resolve]

theorem TwoNew.contraction_kernel (h : TwoNew x y l) (big : 2 ≤ l.length)
    (even : (l.length+1)%2=0) (m : v ∈ words (x::y::l)) (z : h.fresh.trace (col _ v) = 1) :
    v ∈ floorJ x y (x::y::l) := by
  have r := h.pair.end_decomp (.refl _) m
  have bound : plus (x::y::l) ≤ (words l).map (front x y) ⊔ floorJ x y (x::y::l) :=
    (plus_rel _).trans (le_trans le_sup_left le_sup_right)
  obtain ⟨_,⟨a,ma,rfl⟩,b,mb,e⟩ := mem_sup.mp ((sup_le bound h.representatives) r)
  have k := congrArg (fun u => h.fresh.trace (col _ u)) e
  dsimp only at k
  have ne : l ≠ [] := by intro g;simp [g] at big
  rw [col_add,map_mul,h.trace_floor mb,h.trace_front ne ma,mul_one,
      col_add,map_mul,z,one_mul] at k
  rcases cases₂ (ends x y v) with f|f
  · rw [f,zero_smul,col_zero,map_one] at k
    rw [f,zero_smul,add_zero] at e
    rw [←e]
    have p := h.previous (stable h.nd (by omega))
    exact add_mem (p.insertion h (mem_col.mpr ⟨ma,k⟩)) mb
  · rw [f,one_smul,col_wt,h.trace_outer] at k
    exact (h.fresh.outside_span big even (k ▸ col_mem ma)).elim

end
end Br4.LV

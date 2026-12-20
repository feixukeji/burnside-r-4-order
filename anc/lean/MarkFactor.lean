import PolarNaturality

/-! The full-support class of a lift to the marked group depends only on the marked value. This applies also to the component with one extra mark. -/
namespace Br4.NextMark
open Burnside Marks Forms
noncomputable section
variable {r i : ℕ}
set_option maxHeartbeats 1100000

lemma erase_mark (i : Fin r) {u v : B r} (m : mark r u=mark r v) :
    mark r (Br4.erase r i.val u)=mark r (Br4.erase r i.val v) := by
  obtain ⟨g,hg⟩ := deletion i
  have eq : (mark r).comp (Br4.erase r i.val) = g.comp (mark r) := by
    apply PresentedGroup.ext
    intro j
    change mark r (Br4.erase r i.val (x j))=g (Marks.b r j)
    rw [hg,Br4.erase,subst_x,apply_ite (mark r),map_one]
    simp only [Marks.b,Fin.ext_iff]
  exact (DFunLike.congr_fun eq u).trans
    ((congrArg g m).trans (DFunLike.congr_fun eq v).symm)

lemma extract_mark {u v : B r} (m : mark r u=mark r v) (k : ℕ) (h : k≤r) :
    mark r (extract r k u)=mark r (extract r k v) := by
  induction k with
  | zero => exact m
  | succ k ih =>
    have e := ih (by omega)
    rw [extract,extract,map_mul,map_mul,map_inv,map_inv,erase_mark ⟨k,h⟩ e,e]

lemma component_congr (h : 1≤ i) {u v : B (i+1)}
    (e : mark (i+1) u=mark (i+1) v) : component i u=component i v := by
  apply Marks.injective _ h
  exact extract_mark e _ le_rfl

lemma component_zero (h : 1≤ i) {u : B (i+1)}
    (e : mark (i+1) u=1) : component i u=1 := by
  rw [component_congr h (e.trans (map_one _).symm)]
  apply Subtype.ext;apply Subtype.ext
  change q (i+1) (extract (i+1) (i+1) 1)=1
  rw [clean,map_one]

lemma component_eq {u : B (i+1)} (m : u∈L (B (i+1)) i) :
    Polar.projectFull i (Lists.projectLayer _ _ ⟨u,m⟩) = component i u :=
  Subtype.ext (Subtype.ext (keep_agrees m _))

lemma onTop_zero (h : 4≤ i) (ψ : Marks.multilinear (i+1) →* Multiplicative LV.F)
    (a : Slot (B (i+1))) (w : List (Slot (B (i+1))))
    (m : mark (i+1) (Marks.act Slot.val a.val w)=1) :
    Fold.value (law _) (Polar.onTop h ψ) a w=0 := by
  rw [Fold.value,read_idx _ _ _ _ rfl]
  by_cases k : a.idx+cost w=i
  · have n : Marks.act Slot.val a.val w ∈ L (B (i+1)) i := by
      rw [←app_value (law _),←Polar.d_exact (by omega)]
      have g := (applyList (law _) a w).mem
      rw [app_idx,k] at g;exact g
    rw [k,Polar.top_eq h ψ n,component_eq,component_zero (by omega) m,map_one ψ,toAdd_one]
  change (Polar.topRead h ψ (if a.idx+cost w=i then _ else 1)).toAdd=0
  rw [if_neg k,map_one (Polar.topRead h ψ),toAdd_one]

end
end Br4.NextMark

import StageCoverage

/-! The marked evaluation formula for arbitrarily many paired positions, in all relative orders. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {r i : ℕ} [DecidableEq I] {x y z : I} {w t s : List I}
set_option maxHeartbeats 1100000

variable {p : Stages I (i+1)} {f : I → List (Tile (i+1))}

theorem read_stages (hi : 4≤ i) (P : Chart i) (nd : w.Nodup)
    (q : w.Perm (LV.pack (indices p) t)) (m : Complete p t f) :
    rated hi P (w.flatMap (enter p (slots f))) = total P.val.vars
      (fun c => stageReading (colorOf P c) (c P.val.output) p w (shades f (colorOf P c))) := by
  induction p generalizing t f with
  | nil =>
    change w.Perm t at q
    change (t.flatMap (covered f)).Perm _ at m
    obtain ⟨a,b,g⟩ := tile_concat f w
    have k := marked_tiles hi P (w.flatMap f) (by rw [a];exact (q.flatMap_right _).trans m)
    rw [b] at k
    refine k.trans (Finset.sum_congr rfl fun c _ => ?_)
    exact congrArg (played _) (g (colorOf P (color c)))
  | cons z p ih =>
    rcases z with ⟨a,b,d⟩
    have r : LV.TwoNew a b (LV.pack (indices p) t) := ⟨q.nodup_iff.mp nd⟩
    have o := q.trans (stage_perm p a b t)
    let U := enter p (slots f)
    let G := fun u v => rated hi P (w.flatMap (patch U a b u v))
    let R := fun (c : Paint) (u v : Tone) =>
      stageReading (colorOf P c) (c P.val.output) p w
        (patch (shades f (colorOf P c)) a b u v)
    rw [enter,enter_swap _ _ _ _ r]
    refine PairInput.combine G (pair_position hi P U (r.pair.order q)) d
      (R:=R) (U:=P.val.vars) (coloring:=colorOf P) ?_
    intro u v k
    have e := ih o (m.one r k)
    rw [patch_slots,enter_swap _ _ _ _ r] at e
    simp only [patch_shades] at e
    exact e

end
end Br4.NextMark

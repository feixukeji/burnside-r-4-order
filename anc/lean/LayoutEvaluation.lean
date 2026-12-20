import TopReading

/-! Bridge between the circuit identity on words and the endpoint functional on arbitrary formal sums. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {s i : ℕ} [DecidableEq I] {x y z : I} {w t : List I}
set_option maxHeartbeats 1100000

open LV
variable {p : List (I × I)} {f : I → Position s}
variable {μ : Mark (i+1) → Fin s} {c : Fin s} {P : Chart (i+1)}
variable {d : Circuit μ c P} {hi : 3≤ i} {a : I}

lemma Layout.solo (h : Layout μ c f p t) (m : z∈t) (k : (f z).label=c) :
    ∀ u∈t, defaultPaint f c u=NextMark.solo z u := by
  have n := (List.nodup_append.mp (h.covers.nodup_iff.mpr (List.nodup_finRange _))).2.1
  have g := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ n)).mp n
  intro u e
  have p : (f u).label=c ↔ u=z := ⟨fun a => g u e z m (a.trans k.symm),by rintro rfl;exact k⟩
  simp [defaultPaint,NextMark.solo,p]

theorem Layout.score (h : Layout μ c f p t) (m : z∈t) (k : (f z).label=c)
    (nd : (a::w).Nodup) (q : (a::w).Perm (pack p t)) (off : (f a).label≠c)
    (pass : Polar.Pass hi d.toPaired) (onto : Function.Surjective μ) :
    NextMark.score (law s) (NextMark.sampled pass) ((a::w).map (input f)) =
    normal (fun j => (f j).sq) p (a::w) (NextMark.solo z) := by
  rw [h.sampled d hi nd q off pass onto]
  exact normal_eq (h.solo m k) q

theorem Layout.functional (h : Layout μ c f p (a::t)) (m : z∈t) (k : (f z).label=c)
    (nd : (a::pack p t).Nodup) (off : (f a).label≠c)
    (pass : Polar.Pass hi d.toPaired) (onto : Function.Surjective μ)
    {v : V I} (hv : v∈words (pack p t)) :
    Fold.read (law s) (NextMark.sampled pass) (input f a) (input f) v=
    endFunctional (fun j => (f j).sq) p a z v := by
  apply eq_on hv
  intro w q
  rw [Fold.read_wt,endFunctional,app_wt]
  exact h.score (List.mem_cons_of_mem _ m) k ((q.cons a).nodup_iff.mpr nd)
    ((q.cons a).trans (pack_before p _ t)) off pass onto

end
end Br4.NextMark
